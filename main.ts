// Nonogram solver: every line becomes a layered automaton in CNF (unit propagation on it is exact line solving), and
// a CDCL SAT solver (watched literals, 1UIP learning, VSIDS, phase saving, Luby restarts, clause reduction) searches.
// Work is counted in clause visits, never timed, so two runs answer byte for byte the same.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

/** CNF builder: variables 0.., literal 2v (true) or 2v+1 (false). */
class Cnf {
  nv = 0;
  n = 0;
  /** clauses back to back, each its size then its literals */
  flat: number[] = [];
  newVar() { return this.nv++; }
  add(...c: number[]) { this.flat.push(c.length, ...c); this.n++; }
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
  // outs[k], ins[k]: the edges leaving and entering node k (k = i*S + q)
  const outs: number[][] = Array.from({ length: node.length }, () => []), ins: number[][] = outs.map(() => []);
  for (let i = 0; i < n; i++) {
    const sup: number[][] = [[], []];
    for (let q = 0; q < S; q++) {
      const u = node[i * S + q];
      if (u < 0) continue;
      for (const a of [0, 1]) {
        const r = step(q, a), w = r >= 0 ? node[(i + 1) * S + r] : -1;
        if (w < 0) continue;
        const e = f.newVar(), x = 2 * xs[i] + (a ? 0 : 1);
        f.add(2 * e + 1, 2 * u);
        f.add(2 * e + 1, 2 * w);
        f.add(2 * e + 1, x);
        outs[i * S + q].push(2 * e);
        ins[(i + 1) * S + r].push(2 * e);
        sup[a].push(2 * e);
      }
    }
    for (const a of [0, 1]) f.add(2 * xs[i] + (a ? 1 : 0), ...sup[a]);
  }
  node.forEach((u, k) => {
    if (u < 0) return;
    if (outs[k].length) f.add(2 * u + 1, ...outs[k]);
    if (ins[k].length) f.add(2 * u + 1, ...ins[k]);
  });
}

let work = 0;

/** CDCL over f's clauses; returns the value of each variable (1 true, -1 false) or null past the work limit. */
function cdcl(f: Cnf, decide: number, limit: number, phase0: Int8Array): Int8Array | null {
  const V = f.nv;
  let mem = new Int32Array(1 << 22), top = 0;
  const watches: number[][] = Array.from({ length: 2 * V }, () => []);
  const val = new Int8Array(2 * V), level = new Int32Array(V), reason = new Int32Array(V).fill(-1);
  const act = new Float64Array(V), phase = new Int8Array(V), seen = new Uint8Array(V);
  for (let v = 0; v < decide; v++) phase[v] = phase0[v];
  const trail = new Int32Array(V), lim: number[] = [];
  let tn = 0, qh = 0, inc = 1;
  const learnts: number[] = [];
  // clause at r: mem[r] size, mem[r+1] lbd (0 = original, -1 = deleted), mem[r+2..] literals
  const store = (lits: number[], lbd: number) => {
    while (top + lits.length + 2 > mem.length) { const t = new Int32Array(mem.length * 2); t.set(mem); mem = t; }
    const r = top;
    mem[r] = lits.length; mem[r + 1] = lbd;
    for (let k = 0; k < lits.length; k++) mem[r + 2 + k] = lits[k];
    top += lits.length + 2;
    if (lits.length > 1) { watches[lits[0]].push(r); watches[lits[1]].push(r); }
    return r;
  };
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

  const propagate = (): number => {
    while (qh < tn) {
      const fl = trail[qh++] ^ 1, ws = watches[fl];
      let i = 0, j = 0;
      const n = ws.length;
      work += n;
      while (i < n) {
        const r = ws[i++];
        if (mem[r + 1] < 0) continue;
        if (mem[r + 2] === fl) { mem[r + 2] = mem[r + 3]; mem[r + 3] = fl; }
        const first = mem[r + 2];
        if (val[first] === 1) { ws[j++] = r; continue; }
        const end = r + 2 + mem[r];
        let k = r + 4;
        for (; k < end; k++) if (val[mem[k]] !== -1) break;
        if (k < end) { const l = mem[k]; mem[r + 3] = l; mem[k] = fl; watches[l].push(r); continue; }
        ws[j++] = r;
        if (val[first] === -1) { while (i < n) ws[j++] = ws[i++]; ws.length = j; qh = tn; return r; }
        assign(first, r);
      }
      ws.length = j;
    }
    return -1;
  };
  const cancel = (lv: number) => {
    if (lim.length <= lv) return;
    const t = lim[lv];
    for (let k = tn - 1; k >= t; k--) { const v = trail[k] >> 1; val[trail[k]] = val[trail[k] ^ 1] = 0; reason[v] = -1; push(v); }
    tn = qh = t; lim.length = lv;
  };

  for (let i = 0, F = f.flat; i < F.length; i += F[i] + 1) {
    const c = F.slice(i + 1, i + 1 + F[i]);
    if (c.length === 1) { if (val[c[0]] === -1) return null; if (!val[c[0]]) assign(c[0], -1); }
    else store(c, 0);
  }
  f.flat = [];
  if (propagate() >= 0) return null;

  const luby = (i: number) => { let s = 1; while (s < i + 1) s = 2 * s + 1; while (s - 1 !== i) { s >>= 1; if (i >= s) i -= s; } return (s + 1) / 2; };
  let restarts = 0, conflicts = 0, nextRestart = 100, maxLearnts = 20000;
  const learnt: number[] = [];
  for (;;) {
    const confl = propagate();
    if (confl >= 0) {
      conflicts++;
      if (!lim.length) return null;
      // 1UIP: walk the trail back from the conflict until one literal of this level is left
      learnt.length = 1;
      let pathC = 0, p = -1, r = confl, idx = tn - 1;
      const dl = lim.length;
      do {
        for (let k = r + 2 + (p < 0 ? 0 : 1), e = r + 2 + mem[r]; k < e; k++) {
          const q = mem[k], v = q >> 1;
          if (seen[v] || !level[v]) continue;
          seen[v] = 1; bump(v);
          if (level[v] >= dl) pathC++; else learnt.push(q);
        }
        while (!seen[trail[idx] >> 1]) idx--;
        p = trail[idx--];
        r = reason[p >> 1];
        seen[p >> 1] = 0;
      } while (--pathC > 0);
      learnt[0] = p ^ 1;
      // drop literals whose reason is already implied by the rest
      const all = learnt.slice(1);
      let j = 1;
      for (const q of all) {
        const rr = reason[q >> 1];
        let keep = rr < 0;
        if (!keep) for (let k = rr + 3, e = rr + 2 + mem[rr]; k < e; k++) { const u = mem[k] >> 1; if (!seen[u] && level[u]) { keep = true; break; } }
        if (keep) learnt[j++] = q;
      }
      for (const q of all) seen[q >> 1] = 0;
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
      inc *= 1 / 0.95;
      if (work > limit) return null;
    } else {
      if (conflicts >= nextRestart) { cancel(0); nextRestart = conflicts + 100 * luby(++restarts); }
      if (learnts.length - lim.length > maxLearnts) {
        // keep the low-LBD half and every clause that is a reason now
        learnts.sort((a, b) => mem[a + 1] - mem[b + 1]);
        const keep = learnts.length >> 1;
        for (let i = keep; i < learnts.length; i++) {
          const r = learnts[i], v = mem[r + 2] >> 1;
          if (mem[r + 1] > 2 && !(reason[v] === r && val[mem[r + 2]] === 1)) mem[r + 1] = -1;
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

function solve(text: string, budget: number) {
  const l = text.trim().split('\n');
  const [w, h] = l[0].split(' ').map(Number);
  const clue = (s: string) => (s.trim() === '0' ? [] : s.trim().split(/\s+/).map(Number));
  const f = new Cnf();
  f.nv = w * h;
  if (budget >= 0) for (let y = 0; y < h; y++) encodeLine(f, Array.from({ length: w }, (_, x) => y * w + x), clue(l[1 + y]));
  if (budget >= 0) for (let x = 0; x < w; x++) encodeLine(f, Array.from({ length: h }, (_, y) => y * w + x), clue(l[1 + h + x]));
  const a = budget < 0 ? null : cdcl(f, w * h, work + budget, new Int8Array(w * h).fill(-1));
  let out = '';
  for (let y = 0; y < h; y++) {
    for (let x = 0; x < w; x++) out += a && a[y * w + x] > 0 ? '#' : '.';
    out += '\n';
  }
  return { out, ok: !!a, vars: f.nv, clauses: f.n };
}

// The whole set's work: about 15 s here, a third of the wall left for a slower sandbox. Each puzzle may spend its
// share of what is left, so what easy puzzles leave over goes to the harder ones after them.
const ids = readdirSync(I).sort();
const TOTAL = +(process.env.BUDGET ?? 8e7);
ids.forEach((id, k) => {
  const w0 = work;
  const text = readFileSync(join(I, id, 'puzzle.txt'), 'utf8');
  // pass 1 guard: 60-70 a side does not fit this encoding's memory yet, so those get no search (an empty grid)
  const [w, h] = text.split('\n')[0].split(' ').map(Number);
  const r = solve(text, w * h > 3600 ? -1 : (TOTAL - work) / (ids.length - k));
  if (process.env.DEBUG) console.error(id, r.ok ? 'solved' : 'FAILED', r.vars, r.clauses, ((work - w0) / 1e6).toFixed(1) + 'M');
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), r.out);
});
