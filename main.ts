// Nonogram solver: DP line solving + propagation, probing, and depth-first search.
// Deterministic: all search limits are counted in work units, never in wall time.
// Reads /input/<id>/puzzle.txt, writes /output/<id>/solution.txt.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const IN = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const UNK = 0, FILL = 1, EMPTY = 2;

class Contradiction extends Error {}

interface Puzzle { w: number; h: number; rows: number[][]; cols: number[][]; }

function parse(text: string): Puzzle {
  const lines = text.split('\n');
  const [w, h] = lines[0]!.trim().split(/\s+/).map(Number) as [number, number];
  const clue = (s: string | undefined): number[] => {
    const t = (s ?? '').trim();
    if (t === '') return [];
    return t.split(/\s+/).map(Number).filter((x) => x > 0);
  };
  const rows: number[][] = [];
  const cols: number[][] = [];
  for (let r = 0; r < h; r++) rows.push(clue(lines[1 + r]));
  for (let c = 0; c < w; c++) cols.push(clue(lines[1 + h + c]));
  return { w, h, rows, cols };
}

// ---------- line solver ----------
// Scratch buffers sized for the largest line.
const MAXN = 128;
let F = new Uint8Array(0), B = new Uint8Array(0);
const emptyPre = new Int32Array(MAXN + 1);
const fillPre = new Int32Array(MAXN + 1);
const diff = new Int32Array(MAXN + 2);
const canE = new Uint8Array(MAXN);
const lineBuf = new Int8Array(MAXN);
const outBuf = new Int8Array(MAXN);

let work = 0; // global work counter (deterministic budget)

// Solves one line in place into outBuf. Returns false on contradiction.
function solveLine(cells: Int8Array, n: number, blocks: number[]): boolean {
  const k = blocks.length;
  work += (k + 1) * (n + 1);
  const W = n + 2;
  const need = (k + 2) * W;
  if (F.length < need) { F = new Uint8Array(need * 2); B = new Uint8Array(need * 2); }
  emptyPre[0] = 0; fillPre[0] = 0;
  for (let i = 0; i < n; i++) {
    emptyPre[i + 1] = emptyPre[i]! + (cells[i] === EMPTY ? 1 : 0);
    fillPre[i + 1] = fillPre[i]! + (cells[i] === FILL ? 1 : 0);
  }
  // F[j*W+i]: first j blocks fit in [0,i)
  for (let i = 0; i <= n; i++) F[i] = fillPre[i] === 0 ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const L = blocks[j - 1]!;
    const base = j * W, prev = (j - 1) * W;
    F[base] = 0;
    for (let i = 1; i <= n; i++) {
      let v = 0;
      if (F[base + i - 1] && cells[i - 1] !== FILL) v = 1;
      else {
        const s = i - L;
        if (s >= 0 && emptyPre[i] === emptyPre[s]) {
          if (s === 0) v = F[prev] ? 1 : 0;
          else if (cells[s - 1] !== FILL && F[prev + s - 1]) v = 1;
        }
      }
      F[base + i] = v;
    }
  }
  if (!F[k * W + n]) return false;
  // B[j*W+i]: blocks j..k-1 fit in [i,n)
  const total = fillPre[n]!;
  for (let i = 0; i <= n; i++) B[k * W + i] = total - fillPre[i]! === 0 ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const L = blocks[j]!;
    const base = j * W, nxt = (j + 1) * W;
    B[base + n] = 0;
    for (let i = n - 1; i >= 0; i--) {
      let v = 0;
      if (cells[i] !== FILL && B[base + i + 1]) v = 1;
      else {
        const e = i + L;
        if (e <= n && emptyPre[e] === emptyPre[i]) {
          if (e === n) v = B[nxt + n] ? 1 : 0;
          else if (cells[e] !== FILL && B[nxt + e + 1]) v = 1;
        }
      }
      B[base + i] = v;
    }
  }
  diff.fill(0, 0, n + 1);
  canE.fill(0, 0, n);
  for (let i = 0; i < n; i++) {
    if (cells[i] === FILL) continue;
    for (let j = 0; j <= k; j++) {
      if (F[j * W + i] && B[j * W + i + 1]) { canE[i] = 1; break; }
    }
  }
  for (let j = 0; j < k; j++) {
    const L = blocks[j]!;
    const fb = j * W, bb = (j + 1) * W;
    for (let s = 0; s + L <= n; s++) {
      const e = s + L;
      if (emptyPre[e] !== emptyPre[s]) continue;
      const left = s === 0 ? F[fb] : (cells[s - 1] !== FILL && F[fb + s - 1]);
      if (!left) continue;
      const right = e === n ? B[bb + n] : (cells[e] !== FILL && B[bb + e + 1]);
      if (!right) continue;
      diff[s]!++; diff[e]!--;
    }
  }
  let run = 0;
  for (let i = 0; i < n; i++) {
    run += diff[i]!;
    const cf = run > 0, ce = canE[i] === 1;
    if (!cf && !ce) return false;
    outBuf[i] = cf && ce ? UNK : cf ? FILL : EMPTY;
  }
  return true;
}

// ---------- grid state ----------
class Solver {
  p: Puzzle;
  w: number; h: number;
  inQ: Uint8Array; // lines 0..h-1 rows, h..h+w-1 cols
  q: Int32Array; qh = 0; qt = 0; qn = 0;
  constructor(p: Puzzle) {
    this.p = p; this.w = p.w; this.h = p.h;
    const L = p.w + p.h;
    this.inQ = new Uint8Array(L);
    this.q = new Int32Array(L);
  }
  push(line: number) {
    if (this.inQ[line]) return;
    this.inQ[line] = 1;
    this.q[this.qt] = line; this.qt = (this.qt + 1) % this.q.length; this.qn++;
  }
  clearQ() { this.inQ.fill(0); this.qh = this.qt = this.qn = 0; }
  // Propagate until fixpoint. Returns false on contradiction. Records changed cells in log if given.
  propagate(g: Int8Array, log: number[] | null): boolean {
    const { w, h, p } = this;
    while (this.qn > 0) {
      const line = this.q[this.qh]!; this.qh = (this.qh + 1) % this.q.length; this.qn--;
      this.inQ[line] = 0;
      if (line < h) {
        const r = line;
        for (let c = 0; c < w; c++) lineBuf[c] = g[r * w + c]!;
        if (!solveLine(lineBuf, w, p.rows[r]!)) { this.clearQ(); return false; }
        for (let c = 0; c < w; c++) {
          const v = outBuf[c]!;
          if (v !== UNK && lineBuf[c] === UNK) {
            g[r * w + c] = v; if (log) log.push(r * w + c);
            this.push(h + c);
          }
        }
      } else {
        const c = line - h;
        for (let r = 0; r < h; r++) lineBuf[r] = g[r * w + c]!;
        if (!solveLine(lineBuf, h, p.cols[c]!)) { this.clearQ(); return false; }
        for (let r = 0; r < h; r++) {
          const v = outBuf[r]!;
          if (v !== UNK && lineBuf[r] === UNK) {
            g[r * w + c] = v; if (log) log.push(r * w + c);
            this.push(r);
          }
        }
      }
    }
    return true;
  }
  set(g: Int8Array, cell: number, v: number, log: number[] | null): boolean {
    g[cell] = v; if (log) log.push(cell);
    this.push(Math.floor(cell / this.w));
    this.push(this.h + (cell % this.w));
    return this.propagate(g, log);
  }
}

function countUnknown(g: Int8Array): number {
  let n = 0; for (let i = 0; i < g.length; i++) if (g[i] === UNK) n++; return n;
}

// ---------- search ----------
interface Ctx { s: Solver; budget: number; best: Int8Array | null; bestUnk: number; }

// Probe every unknown cell; fix forced cells. Returns false on contradiction,
// otherwise the chosen branching cell (or -1 if solved).
function probe(ctx: Ctx, g: Int8Array): number {
  const s = ctx.s;
  const n = g.length;
  const a = new Int8Array(n), b = new Int8Array(n);
  for (;;) {
    let changed = false;
    let bestCell = -1, bestScore = -1;
    for (let cell = 0; cell < n; cell++) {
      if (g[cell] !== UNK) continue;
      if (work > ctx.budget) return bestCell >= 0 ? bestCell : cell;
      a.set(g); const la: number[] = [];
      const okA = s.set(a, cell, FILL, la);
      b.set(g); const lb: number[] = [];
      const okB = s.set(b, cell, EMPTY, lb);
      if (!okA && !okB) return -2;
      if (!okA || !okB) {
        const src = okA ? a : b;
        g.set(src); changed = true;
        continue;
      }
      // cells forced the same way in both branches
      let common = 0;
      for (const x of la) if (b[x] === a[x] && g[x] === UNK && x !== cell) { g[x] = a[x]!; s.push(Math.floor(x / s.w)); s.push(s.h + (x % s.w)); common++; }
      if (common > 0) {
        if (!s.propagate(g, null)) return -2;
        changed = true;
        continue;
      }
      const score = Math.min(la.length, lb.length) * 4 + la.length + lb.length;
      if (score > bestScore) { bestScore = score; bestCell = cell; }
    }
    if (!changed) return bestCell; // -1 when no unknowns remain
  }
}

function dfs(ctx: Ctx, g: Int8Array, depth: number): Int8Array | null {
  const cell = probe(ctx, g);
  if (cell === -2) return null;
  const unk = countUnknown(g);
  if (unk < ctx.bestUnk) { ctx.bestUnk = unk; ctx.best = Int8Array.from(g); }
  if (cell === -1) return g;
  if (work > ctx.budget) return null;
  for (const v of [FILL, EMPTY]) {
    const c = Int8Array.from(g);
    if (!ctx.s.set(c, cell, v, null)) continue;
    const r = dfs(ctx, c, depth + 1);
    if (r) return r;
    if (work > ctx.budget) return null;
  }
  return null;
}

function verify(p: Puzzle, g: Int8Array): boolean {
  const runs = (get: (i: number) => number, n: number) => {
    const out: number[] = []; let run = 0;
    for (let i = 0; i < n; i++) { if (get(i) === FILL) run++; else if (run) { out.push(run); run = 0; } }
    if (run) out.push(run); return out;
  };
  const eq = (x: number[], y: number[]) => x.length === y.length && x.every((v, i) => v === y[i]);
  for (let r = 0; r < p.h; r++) if (!eq(runs((c) => g[r * p.w + c]!, p.w), p.rows[r]!)) return false;
  for (let c = 0; c < p.w; c++) if (!eq(runs((r) => g[r * p.w + c]!, p.h), p.cols[c]!)) return false;
  return true;
}

function solve(p: Puzzle, budget: number): Int8Array {
  const s = new Solver(p);
  const g = new Int8Array(p.w * p.h);
  for (let i = 0; i < p.h + p.w; i++) s.push(i);
  const ctx: Ctx = { s, budget: work + budget, best: null, bestUnk: Infinity };
  if (s.propagate(g, null)) {
    const r = dfs(ctx, g, 0);
    if (r && verify(p, r)) return r;
    if (ctx.best) return ctx.best;
  }
  return g;
}

// ---------- main ----------
const ids = readdirSync(IN).filter((d) => /^i\d+$/.test(d)).sort();
const puzzles = ids.map((id) => parse(readFileSync(join(IN, id, 'puzzle.txt'), 'utf8')));
// Total work budget, spent smallest puzzle first: each puzzle may use half of what is
// left (the last one all of it), so unused budget flows on to the bigger puzzles.
const TOTAL = Number(process.env.NONO_TOTAL_WORK ?? 8e8);
let remaining = TOTAL;
const order = ids.map((_, i) => i).sort((x, y) => puzzles[x]!.w * puzzles[x]!.h - puzzles[y]!.w * puzzles[y]!.h || x - y);
const results: string[] = new Array(ids.length);
for (let oi = 0; oi < order.length; oi++) {
  const i = order[oi]!;
  const p = puzzles[i]!;
  const share = oi === order.length - 1 ? remaining : remaining * 0.5;
  const start = work;
  const g = solve(p, share);
  const used = work - start;
  remaining = Math.max(0, remaining - used);
  const lines: string[] = [];
  for (let r = 0; r < p.h; r++) {
    let line = '';
    for (let c = 0; c < p.w; c++) line += g[r * p.w + c] === FILL ? '#' : '.';
    lines.push(line);
  }
  results[i] = lines.join('\n') + '\n';
  if (process.env.NONO_DEBUG) process.stderr.write(`${ids[i]} ${p.w}x${p.h} solved=${verify(p, g)} work=${used.toExponential(2)}\n`);
}
for (let i = 0; i < ids.length; i++) {
  mkdirSync(join(OUT, ids[i]!), { recursive: true });
  writeFileSync(join(OUT, ids[i]!, 'solution.txt'), results[i]!);
}
