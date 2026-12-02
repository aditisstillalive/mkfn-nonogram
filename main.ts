// Nonogram solver: every line becomes a layered automaton in CNF (unit propagation on it is exact line solving), and
// a CDCL SAT solver (watched literals, 1UIP learning, VSIDS, phase saving, Luby restarts, clause reduction) searches.
// Work is counted in clause visits, never timed, so two runs answer byte for byte the same.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

/** A growable Int32Array. */
class Ints {
  a = new Int32Array(1 << 16);
  n = 0;
  push(x: number) {
    if (this.n === this.a.length) { const t = new Int32Array(this.n * 2); t.set(this.a); this.a = t; }
    this.a[this.n++] = x;
  }
}

/** CNF builder: variables 0.., literal 2v (true) or 2v+1 (false). Binary clauses are kept apart from longer ones. */
class Cnf {
  nv = 0;
  bin = new Ints();
  /** clauses of 1 or 3+ literals back to back, each its size then its literals */
  long = new Ints();
  newVar() { return this.nv++; }
  add(...c: number[]) {
    if (c.length === 2) { this.bin.push(c[0]); this.bin.push(c[1]); return; }
    this.long.push(c.length);
    for (const l of c) this.long.push(l);
  }
}

/** Adds line constraint: cells xs (variables) read clue c. Nodes are (cell i, pattern position q). */
function encodeLine(f: Cnf, xs: number[], c: number[]) {
  const n = xs.length, T: number[] = [];
  c.forEach((b, j) => { if (j) T.push(0); for (let t = 0; t < b; t++) T.push(1); });
  const m = T.length, S = m + 1;
  // step(q, a): the position after reading a at position q, -1 if a is not allowed there
  const step = (q: number, a: number) =>
    a ? (q < m && T[q] ? q + 1 : -1) : q === 0 || q === m || !T[q - 1] ? q : !T[q] ? q + 1 : -1;
  const live = new Uint8Array((n + 1) * S);
  live[0] = 1;
  for (let i = 0; i < n; i++)
    for (let q = 0; q < S; q++)
      if (live[i * S + q]) for (const a of [0, 1]) { const r = step(q, a); if (r >= 0) live[(i + 1) * S + r] = 1; }
  const back = new Uint8Array((n + 1) * S);
  back[n * S + m] = live[n * S + m];
  for (let i = n - 1; i >= 0; i--)
    for (let q = 0; q < S; q++)
      if (live[i * S + q]) for (const a of [0, 1]) { const r = step(q, a); if (r >= 0 && back[(i + 1) * S + r]) back[i * S + q] = 1; }
  const node = new Int32Array((n + 1) * S).fill(-1);
  for (let k = 0; k < node.length; k++) if (back[k]) node[k] = f.newVar();
  f.add(2 * node[0]);
  f.add(2 * node[n * S + m]);
  // the edges: [from node k, to node t, label a]; an edge is its source node when that has no other way out, or its
  // target node when that has no other way in, and a variable of its own only otherwise
  const edges: number[][] = [], deg = new Int32Array(node.length * 2);
  for (let k = 0; k < n * S; k++)
    if (node[k] >= 0)
      for (const a of [0, 1]) {
        const r = step(k % S, a), t = k - (k % S) + S + r;
        if (r >= 0 && node[t] >= 0) { edges.push([k, t, a]); deg[2 * k]++; deg[2 * t + 1]++; }
      }
  // outs[k], ins[k]: the edge literals leaving and entering node k (k = i*S + q)
  const outs: number[][] = Array.from({ length: node.length }, () => []), ins: number[][] = outs.map(() => []);
  const sup: number[][] = Array.from({ length: 2 * n }, () => []);
  for (const [k, t, a] of edges) {
    const u = 2 * node[k], w = 2 * node[t], i = (k / S) | 0;
    const e = deg[2 * k] === 1 ? u : deg[2 * t + 1] === 1 ? w : 2 * f.newVar();
    if (e !== u) f.add(e + 1, u);
    if (e !== w) f.add(e + 1, w);
    f.add(e + 1, 2 * xs[i] + (a ? 0 : 1));
    outs[k].push(e); ins[t].push(e); sup[2 * i + a].push(e);
  }
  for (let i = 0; i < n; i++) for (const a of [0, 1]) f.add(2 * xs[i] + (a ? 1 : 0), ...sup[2 * i + a]);
  node.forEach((u, k) => {
    if (u < 0) return;
    if (outs[k].length && !outs[k].includes(2 * u)) f.add(2 * u + 1, ...outs[k]);
    if (ins[k].length && !ins[k].includes(2 * u)) f.add(2 * u + 1, ...ins[k]);
  });
}

let work = 0;

/** CDCL over f's clauses; returns the value of each variable (1 true, -1 false) or null past the work limit. */
function cdcl(f: Cnf, decide: number, limit: number, phase0: Int8Array): Int8Array | null {
  const V = f.nv, L = 2 * V;
  // Binary clauses as implication lists: when literal a turns false, bl[bo[a]..bo[a+1]) turn true.
  const B = f.bin.a, nb = f.bin.n, bo = new Int32Array(L + 1), bl = new Int32Array(nb);
  for (let i = 0; i < nb; i++) bo[B[i] + 1]++;
  for (let i = 0; i < L; i++) bo[i + 1] += bo[i];
  const fillAt = bo.slice(0, L);
  for (let i = 0; i < nb; i += 2) { bl[fillAt[B[i]]++] = B[i + 1]; bl[fillAt[B[i + 1]]++] = B[i]; }
  // Longer clauses in one arena, clause r: mem[r] size, mem[r+1] lbd (0 original, -1 deleted), mem[r+2] and
  // mem[r+3] the next clause on the watch lists of its literals mem[r+4] and mem[r+5], then the rest of its literals.
  let mem = new Int32Array(f.long.n * 2 + (1 << 16)), top = 0;
  const head = new Int32Array(L).fill(-1);
  const val = new Int8Array(L), level = new Int32Array(V), reason = new Int32Array(V).fill(-1);
  const act = new Float64Array(V), phase = new Int8Array(V), seen = new Uint8Array(V);
  for (let v = 0; v < decide; v++) phase[v] = phase0[v];
  const trail = new Int32Array(V), lim: number[] = [];
  let tn = 0, qh = 0, inc = 1;
  const learnts: number[] = [];
  const store = (lits: ArrayLike<number>, lbd: number) => {
    const n = lits.length;
    while (top + n + 4 > mem.length) { const t = new Int32Array(mem.length * 2); t.set(mem); mem = t; }
    const r = top;
    mem[r] = n; mem[r + 1] = lbd;
    for (let k = 0; k < n; k++) mem[r + 4 + k] = lits[k];
    mem[r + 2] = head[lits[0]]; head[lits[0]] = r;
    mem[r + 3] = head[lits[1]]; head[lits[1]] = r;
    top += n + 4;
    return r;
  };
  // reason[v]: -1 a decision or a unit, r >= 0 the clause at r, r <= -2 the binary clause with false literal -r-2
  const assign = (l: number, r: number) => {
    val[l] = 1; val[l ^ 1] = -1;
    const v = l >> 1;
    level[v] = lim.length; reason[v] = r; phase[v] = l & 1 ? -1 : 1;
    trail[tn++] = l;
  };
  // VSIDS heap over decision variables 0..decide-1
  const heap: number[] = [], pos = new Int32Array(V).fill(-1);
  const up = (i: number) => {
    const v = heap[i];
    while (i > 0) { const p = (i - 1) >> 1; if (act[heap[p]] >= act[v]) break; heap[i] = heap[p]; pos[heap[i]] = i; i = p; }
    heap[i] = v; pos[v] = i;
  };
  const down = (i: number) => {
    const v = heap[i], n = heap.length;
    for (;;) {
      let c = 2 * i + 1;
      if (c >= n) break;
      if (c + 1 < n && act[heap[c + 1]] > act[heap[c]]) c++;
      if (act[heap[c]] <= act[v]) break;
      heap[i] = heap[c]; pos[heap[i]] = i; i = c;
    }
    heap[i] = v; pos[v] = i;
  };
  const push = (v: number) => { if (v < decide && pos[v] < 0) { heap.push(v); up(heap.length - 1); } };
  const pop = () => {
    const v = heap[0], last = heap.pop()!;
    pos[v] = -1;
    if (heap.length) { heap[0] = last; pos[last] = 0; down(0); }
    return v;
  };
  const bump = (v: number) => {
    if ((act[v] += inc) > 1e100) { for (let u = 0; u < V; u++) act[u] *= 1e-100; inc *= 1e-100; }
    if (pos[v] >= 0) up(pos[v]);
  };
  for (let v = 0; v < decide; v++) push(v);

  // A conflict: -1 none, r >= 0 the clause at r, -2 the binary clause (cA, cB).
  let cA = 0, cB = 0;
  const propagate = (): number => {
    while (qh < tn) {
      const fl = trail[qh++] ^ 1;
      work += bo[fl + 1] - bo[fl];
      for (let k = bo[fl], e = bo[fl + 1]; k < e; k++) {
        const b = bl[k];
        if (val[b] === 1) continue;
        if (val[b] === -1) { cA = fl; cB = b; qh = tn; return -2; }
        assign(b, -2 - fl);
      }
      let prev = -1, r = head[fl];
      while (r >= 0) {
        work++;
        const s = mem[r + 4] === fl ? 2 : 3, next = mem[r + s];
        if (mem[r + 1] >= 0) {
          if (s === 2) { mem[r + 4] = mem[r + 5]; mem[r + 5] = fl; const t = mem[r + 2]; mem[r + 2] = mem[r + 3]; mem[r + 3] = t; }
          const first = mem[r + 4];
          if (val[first] === 1) { prev = r; r = next; continue; }
          const end = r + 4 + mem[r];
          let k = r + 6;
          while (k < end && val[mem[k]] === -1) k++;
          if (k === end) {
            if (val[first] === -1) { qh = tn; return r; }
            assign(first, r);
            prev = r; r = next; continue;
          }
          // move this watch from fl to the free literal mem[k]
          const l = mem[k];
          mem[r + 5] = l; mem[k] = fl;
          mem[r + 3] = head[l]; head[l] = r;
        }
        // unlink r from fl's list (it moved, or it was deleted)
        if (prev < 0) head[fl] = next; else mem[prev + (mem[prev + 4] === fl ? 2 : 3)] = next;
        r = next;
      }
    }
    return -1;
  };
  const cancel = (lv: number) => {
    if (lim.length <= lv) return;
    const t = lim[lv];
    for (let k = tn - 1; k >= t; k--) { const v = trail[k] >> 1; val[trail[k]] = val[trail[k] ^ 1] = 0; reason[v] = -1; push(v); }
    tn = qh = t; lim.length = lv;
  };

  for (let i = 0, F = f.long.a; i < f.long.n; i += F[i] + 1) {
    if (F[i] > 1) { store(F.subarray(i + 1, i + 1 + F[i]), 0); continue; }
    const u = F[i + 1];
    if (val[u] === -1) return null;
    if (!val[u]) assign(u, -1);
  }
  if (propagate() !== -1) return null;

  const luby = (i: number) => { let s = 1; while (s < i + 1) s = 2 * s + 1; while (s - 1 !== i) { s >>= 1; if (i >= s) i -= s; } return (s + 1) / 2; };
  let restarts = 0, conflicts = 0, nextRestart = 100, maxLearnts = 20000;
  const learnt: number[] = [];
  for (;;) {
    const confl = propagate();
    if (confl !== -1) {
      conflicts++;
      if (!lim.length) return null;
      // 1UIP: walk the trail back from the conflict until one literal of this level is left
      learnt.length = 1;
      let pathC = 0, p = -1, r = confl, idx = tn - 1;
      const dl = lim.length;
      const see = (q: number) => {
        const v = q >> 1;
        if (seen[v] || !level[v]) return;
        seen[v] = 1; bump(v);
        if (level[v] >= dl) pathC++; else learnt.push(q);
      };
      if (r === -2) { see(cA); see(cB); }
      else for (let k = r + 4, e = k + mem[r]; k < e; k++) see(mem[k]);
      for (;;) {
        while (!seen[trail[idx] >> 1]) idx--;
        p = trail[idx--];
        seen[p >> 1] = 0;
        if (--pathC === 0) break;
        r = reason[p >> 1];
        if (r < 0) see(-2 - r);
        else for (let k = r + 5, e = r + 4 + mem[r]; k < e; k++) see(mem[k]);
      }
      learnt[0] = p ^ 1;
      // drop literals the rest imply: walk each one's reasons back, through implied literals only, to the clause
      const all = learnt.slice(1), clear: number[] = [];
      let levels = 0;
      for (const q of all) levels |= 1 << (level[q >> 1] & 31);
      const implied = (q: number) => {
        const stack = [q], top0 = clear.length;
        while (stack.length) {
          const r = reason[stack.pop()! >> 1];
          for (let k = r < 0 ? -1 : r + 5, e = r < 0 ? 0 : r + 4 + mem[r]; k < e; k++) {
            const l = k < 0 ? -2 - r : mem[k], v = l >> 1;
            if (seen[v] || !level[v]) continue;
            if (reason[v] === -1 || !(levels & (1 << (level[v] & 31)))) {
              for (let t = top0; t < clear.length; t++) seen[clear[t]] = 0;
              clear.length = top0;
              return false;
            }
            seen[v] = 1; stack.push(l); clear.push(v);
          }
        }
        return true;
      };
      let j = 1;
      for (const q of all) if (reason[q >> 1] === -1 || !implied(q)) learnt[j++] = q;
      for (const q of all) seen[q >> 1] = 0;
      for (const v of clear) seen[v] = 0;
      learnt.length = j;
      let bt = 0;
      for (let i = 1; i < j; i++) if (level[learnt[i] >> 1] > bt) { bt = level[learnt[i] >> 1]; const t = learnt[1]; learnt[1] = learnt[i]; learnt[i] = t; }
      cancel(bt);
      if (j === 1) assign(learnt[0], -1);
      else {
        const lv = new Set<number>();
        for (const l of learnt) lv.add(level[l >> 1]);
        const cr = store(learnt, lv.size);
        learnts.push(cr);
        assign(learnt[0], cr);
      }
      inc *= 1 / 0.9;
      if (work > limit) return null;
    } else {
      if (conflicts >= nextRestart) { cancel(0); nextRestart = conflicts + 100 * luby(++restarts); }
      if (learnts.length - lim.length > maxLearnts) {
        // keep the low-LBD half and every clause that is a reason now
        learnts.sort((a, b) => mem[a + 1] - mem[b + 1]);
        const keep = learnts.length >> 1;
        for (let i = keep; i < learnts.length; i++) {
          const r = learnts[i], v = mem[r + 4] >> 1;
          if (mem[r + 1] > 2 && !(reason[v] === r && val[mem[r + 4]] === 1)) mem[r + 1] = -1;
        }
        let j = 0;
        for (const r of learnts) if (mem[r + 1] >= 0) learnts[j++] = r;
        learnts.length = j;
        maxLearnts *= 1.1;
      }
      let v = -1;
      while (heap.length) { const u = pop(); if (!val[2 * u]) { v = u; break; } }
      if (v < 0) {
        // every cell is set: the line encoding is exact, so the remaining variables are free
        const out = new Int8Array(V);
        for (let u = 0; u < V; u++) out[u] = val[2 * u] || -1;
        return out;
      }
      lim.push(tn);
      assign(2 * v + (phase[v] > 0 ? 0 : 1), -1);
    }
  }
}

/** The share of clue c's placements on n free cells that fill each cell. */
function odds(n: number, c: number[]) {
  const k = c.length, row = () => new Float64Array(n + 2);
  // F[j][i]: placements of blocks 0..j-1 in cells [0,i); G[j][i]: of blocks j..k-1 in cells [i,n)
  const F = Array.from({ length: k + 1 }, row), G = Array.from({ length: k + 1 }, row);
  F[0].fill(1); G[k].fill(1);
  for (let j = 1; j <= k; j++)
    for (let i = 1; i <= n; i++) { const s = i - c[j - 1]; F[j][i] = F[j][i - 1] + (s < 0 ? 0 : s ? F[j - 1][s - 1] : +(j === 1)); }
  for (let j = k - 1; j >= 0; j--)
    for (let i = n - 1; i >= 0; i--) { const e = i + c[j]; G[j][i] = G[j][i + 1] + (e > n ? 0 : e < n ? G[j + 1][e + 1] : +(j === k - 1)); }
  const d = new Float64Array(n + 1), P = new Float64Array(n);
  for (let j = 0; j < k; j++)
    for (let s = 0; s + c[j] <= n; s++) {
      const e = s + c[j], x = (s ? F[j][s - 1] : +(j === 0)) * (e < n ? G[j + 1][e + 1] : +(j === k - 1));
      d[s] += x; d[e] -= x;
    }
  for (let i = 0, r = 0; i < n; i++) P[i] = (r += d[i]) / F[k][n];
  return P;
}

function solve(text: string, budget: number) {
  const l = text.trim().split('\n');
  const [w, h] = l[0].split(' ').map(Number);
  const clue = (s: string) => (s.trim() === '0' ? [] : s.trim().split(/\s+/).map(Number));
  const f = new Cnf();
  f.nv = w * h;
  for (let y = 0; y < h; y++) encodeLine(f, Array.from({ length: w }, (_, x) => y * w + x), clue(l[1 + y]));
  for (let x = 0; x < w; x++) encodeLine(f, Array.from({ length: h }, (_, y) => y * w + x), clue(l[1 + h + x]));
  // first phase of each cell: filled when its row's and column's odds together favour it
  const phase = new Int8Array(w * h).fill(-1);
  const R = Array.from({ length: h }, (_, y) => odds(w, clue(l[1 + y])));
  for (let x = 0; x < w; x++) odds(h, clue(l[1 + h + x])).forEach((b, y) => { const a = R[y][x]; if (a * b > (1 - a) * (1 - b)) phase[y * w + x] = 1; });
  const a = cdcl(f, w * h, work + budget, phase);
  let out = '';
  for (let y = 0; y < h; y++) {
    for (let x = 0; x < w; x++) out += a && a[y * w + x] > 0 ? '#' : '.';
    out += '\n';
  }
  return out;
}

// The whole set's work, in clause visits: about 21 s in the kit's docker grader, under half the 60 s wall. Each
// puzzle may spend its weighted share of what is left, so what easy puzzles leave goes to the ones after them; up to
// 50 a side weighs 40, as those are nearly always in reach, and 60 to 70 a side weighs 1.
const ids = readdirSync(I).sort();
const texts = ids.map((id) => readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
const weight = texts.map((t) => (Math.max(...t.split('\n')[0].split(' ').map(Number)) > 55 ? 1 : 40));
const TOTAL = 1.8e8;
ids.forEach((id, k) => {
  const share = weight[k] / weight.slice(k).reduce((s, x) => s + x, 0);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), solve(texts[k], (TOTAL - work) * share));
});
