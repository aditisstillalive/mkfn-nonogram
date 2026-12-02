// Nonogram solver. RRR (divide and concur over row and column copies, line projections by DP) solves most puzzles;
// one of up to 55 a side that RRR leaves goes to CDCL: each row and column a layered automaton over its clue, in
// CNF so that unit propagation is exact line solving, searched by a SAT solver (binary implication lists, linked
// watches, 1UIP with recursive minimisation, VSIDS over the cells, Luby restarts, LBD reduction).
// Work is counted in steps and visits, never timed, so two runs write the same bytes.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input', O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
// literal 2v is v true, 2v+1 v false; binary clauses go to bin, the others to lng as size then literals
let work = 0, nv = 0, bin: number[] = [], lng: number[] = [];
const add = (...c: number[]) => (c.length == 2 ? bin.push(...c) : lng.push(c.length, ...c));

// Line over cell variables xs with clue c. Node (i, q): q cells of the pattern T read after i cells. An edge reads 0
// or 1; it is its source node when that has one way out, its target when that has one way in, else a new variable.
function line(xs: number[], c: number[]) {
  const n = xs.length, T: number[] = [];
  c.forEach((b, j) => { if (j) T.push(0); while (b--) T.push(1); });
  const m = T.length, S = m + 1, N = (n + 1) * S;
  const step = (q: number, a: number) => (a ? (q < m && T[q] ? q + 1 : -1) : !q || q == m || !T[q - 1] ? q : !T[q] ? q + 1 : -1);
  const fw = new Uint8Array(N), bk = new Uint8Array(N), node = new Int32Array(N).fill(-1), deg = new Int32Array(2 * N);
  fw[0] = 1;
  for (let k = 0; k < n * S; k++) if (fw[k]) for (const a of [0, 1]) { const r = step(k % S, a); if (r >= 0) fw[k - (k % S) + S + r] = 1; }
  bk[N - 1] = fw[N - 1];
  for (let k = n * S; k--; ) if (fw[k]) for (const a of [0, 1]) { const r = step(k % S, a); if (r >= 0 && bk[k - (k % S) + S + r]) bk[k] = 1; }
  for (let k = 0; k < N; k++) if (bk[k]) node[k] = nv++;
  add(2 * node[0]);
  add(2 * node[N - 1]);
  const E: number[][] = [], out: number[][] = [], inn: number[][] = [], sup: number[][] = [];
  for (let k = 0; k < n * S; k++)
    if (node[k] >= 0)
      for (const a of [0, 1]) {
        const r = step(k % S, a), t = k - (k % S) + S + r;
        if (r >= 0 && node[t] >= 0) { E.push([k, t, a]); deg[2 * k]++; deg[2 * t + 1]++; }
      }
  for (const [k, t, a] of E) {
    const u = 2 * node[k], w = 2 * node[t], i = (k / S) | 0, e = deg[2 * k] == 1 ? u : deg[2 * t + 1] == 1 ? w : 2 * nv++;
    if (e != u) add(e + 1, u);
    if (e != w) add(e + 1, w);
    add(e + 1, 2 * xs[i] + 1 - a);
    (out[k] ??= []).push(e); (inn[t] ??= []).push(e); (sup[2 * i + a] ??= []).push(e);
  }
  for (let i = 0; i < 2 * n; i++) add(2 * xs[i >> 1] + (i & 1), ...(sup[i] ?? []));
  node.forEach((u, k) => { if (u >= 0) for (const L of [out[k], inn[k]]) if (L && !L.includes(2 * u)) add(2 * u + 1, ...L); });
}

// CDCL over bin and lng with cells 0..D-1 as the decisions; the variables' values, or null past the work limit.
function cdcl(D: number, limit: number, ph: Int8Array) {
  const V = nv, L = 2 * V, nb = bin.length, bo = new Int32Array(L + 1), bl = new Int32Array(nb);
  for (const x of bin) bo[x + 1]++;
  for (let i = 0; i < L; i++) bo[i + 1] += bo[i];
  const at = bo.slice(0, L);
  for (let i = 0; i < nb; i += 2) { bl[at[bin[i]]++] = bin[i + 1]; bl[at[bin[i + 1]]++] = bin[i]; }
  // clause r: mem[r] size, [r+1] lbd (-1 deleted), [r+2] and [r+3] next on the watch lists of [r+4] and [r+5]
  let mem = new Int32Array(lng.length * 2 + 65536), top = 0, tn = 0, qh = 0, inc = 1, cA = 0, cB = 0;
  const head = new Int32Array(L).fill(-1), val = new Int8Array(L), lev = new Int32Array(V), act = new Float64Array(V);
  // why[v]: -1 decision or unit, r >= 0 clause r, r <= -2 the binary clause whose false literal is -2-r
  const why = new Int32Array(V).fill(-1), seen = new Uint8Array(V), trail = new Int32Array(V), pos = new Int32Array(V).fill(-1);
  const phase = new Int8Array(V), lim: number[] = [], heap: number[] = [];
  let learnts: number[] = [];
  phase.set(ph);
  const store = (c: ArrayLike<number>, lbd: number) => {
    const n = c.length, r = top;
    while (top + n + 4 > mem.length) { const t = new Int32Array(mem.length * 2); t.set(mem); mem = t; }
    mem.set(c, r + 4); mem[r] = n; mem[r + 1] = lbd;
    mem[r + 2] = head[c[0]]; head[c[0]] = r; mem[r + 3] = head[c[1]]; head[c[1]] = r;
    top += n + 4;
    return r;
  };
  const assign = (l: number, r: number) => {
    const v = l >> 1;
    val[l] = 1; val[l ^ 1] = -1; lev[v] = lim.length; why[v] = r; phase[v] = l & 1 ? -1 : 1; trail[tn++] = l;
  };
  // VSIDS max-heap
  const up = (i: number) => {
    const v = heap[i];
    for (let p; i && act[heap[(p = (i - 1) >> 1)]] < act[v]; i = p) pos[(heap[i] = heap[p])] = i;
    pos[(heap[i] = v)] = i;
  };
  const down = (i: number) => {
    const v = heap[i], n = heap.length;
    for (let c; (c = 2 * i + 1) < n; i = c) {
      if (c + 1 < n && act[heap[c + 1]] > act[heap[c]]) c++;
      if (act[heap[c]] <= act[v]) break;
      pos[(heap[i] = heap[c])] = i;
    }
    pos[(heap[i] = v)] = i;
  };
  const push = (v: number) => { if (v < D && pos[v] < 0) { heap.push(v); up(heap.length - 1); } };
  const bump = (v: number) => {
    if ((act[v] += inc) > 1e100) { for (let u = 0; u < V; u++) act[u] *= 1e-100; inc *= 1e-100; }
    if (pos[v] >= 0) up(pos[v]);
  };
  for (let v = 0; v < D; v++) push(v);
  // the conflict: -1 none, r >= 0 clause r, -2 the binary clause (cA, cB)
  const propagate = () => {
    while (qh < tn) {
      const fl = trail[qh++] ^ 1;
      work += bo[fl + 1] - bo[fl];
      for (let k = bo[fl]; k < bo[fl + 1]; k++) {
        const b = bl[k];
        if (val[b] > 0) continue;
        if (val[b] < 0) { cA = fl; cB = b; qh = tn; return -2; }
        assign(b, -2 - fl);
      }
      for (let p = -1, r = head[fl]; r >= 0; ) {
        work++;
        const s = mem[r + 4] == fl ? 2 : 3, next = mem[r + s];
        if (mem[r + 1] >= 0) {
          if (s == 2) { mem[r + 4] = mem[r + 5]; mem[r + 5] = fl; const t = mem[r + 2]; mem[r + 2] = mem[r + 3]; mem[r + 3] = t; }
          const first = mem[r + 4], end = r + 4 + mem[r];
          let k = r + 6;
          if (val[first] > 0) { p = r; r = next; continue; }
          while (k < end && val[mem[k]] < 0) k++;
          if (k == end) {
            if (val[first] < 0) { qh = tn; return r; }
            assign(first, r);
            p = r; r = next; continue;
          }
          const l = mem[k]; // the watch moves from fl to l
          mem[r + 5] = l; mem[k] = fl; mem[r + 3] = head[l]; head[l] = r;
        }
        if (p < 0) head[fl] = next; else mem[p + (mem[p + 4] == fl ? 2 : 3)] = next;
        r = next;
      }
    }
    return -1;
  };
  const cancel = (lv: number) => {
    if (lim.length <= lv) return;
    for (let k = tn - 1; k >= lim[lv]; k--) { const v = trail[k] >> 1; val[trail[k]] = val[trail[k] ^ 1] = 0; why[v] = -1; push(v); }
    tn = qh = lim[lv]; lim.length = lv;
  };
  for (let i = 0; i < lng.length; i += lng[i] + 1) {
    const u = lng[i + 1];
    if (lng[i] > 1) store(lng.slice(i + 1, i + 1 + lng[i]), 0);
    else if (val[u] < 0) return null;
    else if (!val[u]) assign(u, -1);
  }
  if (propagate() != -1) return null;
  const luby = (i: number) => { let s = 1; while (s < i + 1) s = 2 * s + 1; while (s - 1 != i) { s >>= 1; if (i >= s) i -= s; } return (s + 1) / 2; };
  let restarts = 0, conflicts = 0, nextRestart = 100, maxLearnts = 20000;
  const learnt: number[] = [];
  for (;;) {
    let r = propagate();
    if (r != -1) {
      conflicts++;
      if (!lim.length) return null;
      // 1UIP: walk the trail back from the conflict until one literal of this level is left
      let open = 0, p = -1, idx = tn - 1;
      const dl = lim.length;
      const see = (q: number) => {
        const v = q >> 1;
        if (seen[v] || !lev[v]) return;
        seen[v] = 1; bump(v);
        if (lev[v] >= dl) open++; else learnt.push(q);
      };
      learnt.length = 1;
      if (r == -2) { see(cA); see(cB); } else for (let k = r + 4; k < r + 4 + mem[r]; k++) see(mem[k]);
      for (;;) {
        while (!seen[trail[idx] >> 1]) idx--;
        p = trail[idx--];
        seen[p >> 1] = 0;
        if (!--open) break;
        r = why[p >> 1];
        if (r < 0) see(-2 - r); else for (let k = r + 5; k < r + 4 + mem[r]; k++) see(mem[k]);
      }
      learnt[0] = p ^ 1;
      // drop literals the rest imply: walk back their reasons, through implied literals of the clause's levels only
      const all = learnt.slice(1), clear: number[] = [];
      let levels = 0;
      for (const q of all) levels |= 1 << (lev[q >> 1] & 31);
      const implied = (q: number) => {
        const stack = [q], c0 = clear.length;
        while (stack.length) {
          const r = why[stack.pop()! >> 1];
          for (let k = r < 0 ? -1 : r + 5, e = r < 0 ? 0 : r + 4 + mem[r]; k < e; k++) {
            const l = k < 0 ? -2 - r : mem[k], v = l >> 1;
            if (seen[v] || !lev[v]) continue;
            if (why[v] == -1 || !(levels & (1 << (lev[v] & 31)))) {
              for (let t = c0; t < clear.length; t++) seen[clear[t]] = 0;
              clear.length = c0;
              return false;
            }
            seen[v] = 1; stack.push(l); clear.push(v);
          }
        }
        return true;
      };
      let j = 1, bt = 0;
      for (const q of all) if (why[q >> 1] == -1 || !implied(q)) learnt[j++] = q;
      for (const q of all) seen[q >> 1] = 0;
      for (const v of clear) seen[v] = 0;
      learnt.length = j;
      for (let i = 1; i < j; i++) if (lev[learnt[i] >> 1] > bt) { bt = lev[learnt[i] >> 1]; [learnt[1], learnt[i]] = [learnt[i], learnt[1]]; }
      cancel(bt);
      if (j == 1) assign(learnt[0], -1);
      else {
        const cr = store(learnt, new Set(learnt.map((l) => lev[l >> 1])).size);
        learnts.push(cr);
        assign(learnt[0], cr);
      }
      inc *= 1 / 0.9;
      if (work > limit) return null;
      continue;
    }
    if (conflicts >= nextRestart) { cancel(0); nextRestart = conflicts + 100 * luby(++restarts); }
    if (learnts.length - lim.length > maxLearnts) {
      // keep the low-LBD half and every clause that is a reason now
      learnts.sort((a, b) => mem[a + 1] - mem[b + 1]);
      for (let i = learnts.length >> 1; i < learnts.length; i++) {
        const r = learnts[i];
        if (mem[r + 1] > 2 && !(why[mem[r + 4] >> 1] == r && val[mem[r + 4]] > 0)) mem[r + 1] = -1;
      }
      learnts = learnts.filter((r) => mem[r + 1] >= 0);
      maxLearnts *= 1.1;
    }
    let v = -1;
    while (heap.length) {
      const u = heap[0], last = heap.pop()!;
      pos[u] = -1;
      if (heap.length) { pos[(heap[0] = last)] = 0; down(0); }
      if (!val[2 * u]) { v = u; break; }
    }
    if (v < 0) return val; // every cell is set, and the line encoding is exact
    lim.push(tn);
    assign(2 * v + (phase[v] > 0 ? 0 : 1), -1);
  }
}

// The nearest line to the scores s (one per cell) that meets clue c: the 0/1 line maximising the sum of s over its
// filled cells, by DP over block ends. g[j*(n+1)+i]: best with blocks 1..j inside cells [0,i), row 0 all zero;
// block j can only end in [e, e+slack], so only that stretch is computed. Block j ends at i where g steps up.
const P = new Float64Array(80), g = new Float64Array(80 * 80);
function proj(s: Float64Array, c: number[], out: Float64Array) {
  const n = s.length, k = c.length, W = n + 1;
  let slack = W, e = -1, i = n;
  for (let i = 0; i < n; i++) P[i + 1] = P[i] + s[i];
  for (const L of c) slack -= L + 1;
  g.fill(0, 0, W);
  for (let j = 1; j <= k; j++) {
    const L = c[j - 1], r = j * W, q = r - W - L - +(j > 1);
    let best = -Infinity;
    e += L + 1;
    for (let i = e; i <= e + slack; i++) {
      const v = g[q + i] + P[i] - P[i - L];
      if (v > best) best = v;
      g[r + i] = best;
    }
  }
  out.fill(0);
  for (let j = k; j; j--) {
    const L = c[j - 1];
    while (i > e && g[j * W + i] == g[j * W + i - 1]) i--;
    out.fill(1, i - L, i);
    i -= L + 1; e -= L + 1;
  }
}

// RRR (reflect-reflect-relax, a divide-and-concur method): each cell has a row copy and a column copy. Each step
// reflects through concur (both copies take their mean; the reflection swaps them), projects every row and every
// column to its nearest valid line, and moves each copy half way from the mean toward its projection. Done when
// the rows' projection also meets every column clue. Each step costs 1.5*w*h work, a CDCL visit being 1.
function rrr(w: number, h: number, R: number[][], C: number[][], limit: number) {
  const N = w * h, xr = new Float64Array(N), xc = new Float64Array(N), pr = new Float64Array(N), pc = new Float64Array(N);
  const s = new Float64Array(w), o = new Float64Array(w), t = new Float64Array(h), u = new Float64Array(h);
  let seed = 12345;
  for (let i = 0; i < N; i++) xr[i] = xc[i] = (seed = (seed * 1103515245 + 12345) >>> 0) / 2 ** 32;
  while (work < limit) {
    work += 1.5 * N;
    for (let y = 0; y < h; y++) {
      for (let x = 0; x < w; x++) s[x] = 2 * xc[y * w + x] - 1;
      proj(s, R[y], o);
      pr.set(o, y * w);
    }
    for (let x = 0; x < w; x++) {
      for (let y = 0; y < h; y++) t[y] = 2 * xr[y * w + x] - 1;
      proj(t, C[x], u);
      for (let y = 0; y < h; y++) pc[y * w + x] = u[y];
    }
    for (let i = 0; i < N; i++) { const a = (xr[i] + xc[i]) / 2; xr[i] += (pr[i] - a) / 2; xc[i] += (pc[i] - a) / 2; }
    let ok = 1;
    for (let x = 0; x < w && ok; x++) {
      let j = 0, run = 0;
      for (let y = 0; y <= h; y++) if (y < h && pr[y * w + x]) run++; else if (run) { ok &&= +(C[x][j++] == run); run = 0; }
      ok &&= +(j == C[x].length);
    }
    if (ok) return [pr, 1] as const;
  }
  return [pr, 0] as const;
}

// RRR first. A puzzle of up to 55 a side that RRR leaves after 2.2e7 work goes to CDCL, its phases RRR's last rows.
function solve(text: string, budget: number) {
  const l = text.trim().split('\n'), [w, h] = l[0].split(' ').map(Number);
  const clue = (y: number) => (l[1 + y].trim() == '0' ? [] : l[1 + y].trim().split(/\s+/).map(Number));
  const cells = (n: number, f: (i: number) => number) => Array.from({ length: n }, (_, i) => f(i));
  const R = cells(h, clue), C = cells(w, (x) => clue(h + x)), end = work + budget, big = w > 55 || h > 55;
  let [a, ok] = rrr(w, h, R, C, big ? end : Math.min(end, work + 2.2e7));
  if (!ok && !big) {
    nv = w * h; bin = []; lng = [];
    R.forEach((c, y) => line(cells(w, (x) => y * w + x), c));
    C.forEach((c, x) => line(cells(h, (y) => y * w + x), c));
    const v = cdcl(w * h, end, Int8Array.from(a, (b) => 2 * b - 1));
    a = cells(w * h, (i) => +(v && v[2 * i] > 0));
  }
  return cells(h, (y) => cells(w, (x) => (a[y * w + x] ? '#' : '.')).join('') + '\n').join('');
}

// The set's work: 1.6e8, at most about 20 s in the kit's docker image. Each puzzle may spend its weighted share of what is
// left: up to 55 a side weighs 3 and 60 to 70 a side 1, though the smaller ones nearly always need far less.
// Smallest puzzles (w*h) first, id breaking ties. A puzzle whose solve throws still gets an all-empty grid of its
// size, so every instance is answered in format.
const jobs = readdirSync(I).sort().map((id) => {
  const text = readFileSync(`${I}/${id}/puzzle.txt`, 'utf8'), [w, h] = text.trim().split('\n')[0].split(' ').map(Number);
  return { id, text, w, h, weight: w > 55 || h > 55 ? 1 : 3 };
}).sort((a, b) => a.w * a.h - b.w * b.h || (a.id < b.id ? -1 : 1));
jobs.forEach((p, k) => {
  const share = p.weight / jobs.slice(k).reduce((s, q) => s + q.weight, 0);
  let out: string;
  try { out = solve(p.text, (1.6e8 - work) * share); } catch { out = ('.'.repeat(p.w) + '\n').repeat(p.h); }
  mkdirSync(`${O}/${p.id}`, { recursive: true });
  writeFileSync(`${O}/${p.id}/solution.txt`, out);
});
