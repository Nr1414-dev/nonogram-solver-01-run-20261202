// Nonogram solver v3 — Opsi B revisi (ditulis segar dari nol).
// Line solver exact (DP forward/backward) + probing penuh (fixpoint) + DFS trail.
// Probing: pass penuh atas semua sel unknown; abort kalau satu pass menyelesaikan
// <2% unknown (aturan progres, koreksi Muse kedua v2); cap 100.000 line solve
// per puzzle hanya sebagai backstop. Deterministik: cutoff berbasis kerja.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;
const CAP = 1000000; // cap hitung placement (hindari overflow, cukup untuk heuristik)
const CACHE_MAX = 50000;

// ---- scratch buffers (pre-alokasi sekali, dipakai ulang) ----
const MAXL = 128;
const MAXK = 64;
const STRIDE = MAXL + 1;
const pref = new Uint8Array((MAXK + 1) * STRIDE);
const suff = new Uint8Array((MAXK + 1) * STRIDE);
const waysF = new Float64Array((MAXK + 1) * STRIDE);
const waysB = new Float64Array((MAXK + 1) * STRIDE);
const fillPref = new Int32Array(MAXL + 1);
const emptyPref = new Int32Array(MAXL + 1);
const diffFill = new Float64Array(MAXL + 1);
const lineBuf = new Int8Array(MAXL);
const forcedBuf = new Int8Array(MAXL);
const fillCntBuf = new Float64Array(MAXL);

// Hasil solveLine (dipakai ulang, jangan disimpan antar panggilan).
const lineRes = {
  forced: new Int8Array(MAXL), // 0 = tidak dipaksa, 1 = paksa filled, 2 = paksa empty
  fillCnt: new Float64Array(MAXL),
  total: 0, // jumlah placement valid (cap CAP)
  contradiction: false,
  cached: false, // true bila hasil dari cache (tidak dihitung sebagai kerja)
};

// Cache hasil DP per (clue + pola line). Hanya lookup key-value, tidak pernah diiterasi.
const lineCache = new Map();

function cacheKey(clue, line, L) {
  let s = clue.join(',') + '|';
  for (let i = 0; i < L; i++) s += line[i];
  return s;
}

type Puzzle = { w: number; h: number; rows: number[][]; cols: number[][] };

// Guard (a): validasi format puzzle input. Lempar error kalau tidak valid.
function parsePuzzle(text, id) {
  const raw = text.split('\n');
  const lines = [];
  for (let i = 0; i < raw.length; i++) {
    const t = raw[i].trim();
    if (t.length > 0) lines.push(t);
  }
  if (lines.length < 1) throw new Error(id + ': empty puzzle');
  const head = lines[0].split(/\s+/);
  if (head.length !== 2) throw new Error(id + ': bad header');
  const w = Number(head[0]);
  const h = Number(head[1]);
  if (!Number.isInteger(w) || !Number.isInteger(h) || w < 1 || h < 1 || w > 128 || h > 128) {
    throw new Error(id + ': bad dimensions');
  }
  if (lines.length < 1 + h + w) throw new Error(id + ': missing clue lines');
  const parseClue = (s, maxLen) => {
    if (s === '0') return [];
    const parts = s.split(/\s+/);
    const out = [];
    let sum = 0;
    for (let i = 0; i < parts.length; i++) {
      const n = Number(parts[i]);
      if (!Number.isInteger(n) || n < 1) throw new Error(id + ': bad clue number');
      out.push(n);
      sum += n;
    }
    if (sum + out.length - 1 > maxLen) throw new Error(id + ': clue too long');
    return out;
  };
  const rows = [];
  for (let i = 0; i < h; i++) rows.push(parseClue(lines[1 + i], w));
  const cols = [];
  for (let i = 0; i < w; i++) cols.push(parseClue(lines[1 + h + i], h));
  return { w, h, rows, cols };
}

// Line solver exact: DP forward/backward + hitung placement.
// clue: number[], line: Int8Array (0/1/2) panjang L. Isi lineRes, kembalikan lineRes.
function solveLine(clue, line, L) {
  const key = cacheKey(clue, line, L);
  const hit = lineCache.get(key);
  if (hit) {
    lineRes.forced.set(hit.forced.subarray(0, L));
    lineRes.fillCnt.set(hit.fillCnt.subarray(0, L));
    lineRes.total = hit.total;
    lineRes.contradiction = hit.contradiction;
    lineRes.cached = true;
    return lineRes;
  }
  const k = clue.length;
  const res = computeLine(clue, line, L, k);
  if (lineCache.size >= CACHE_MAX) lineCache.clear();
  lineCache.set(key, {
    forced: res.forced.slice(0, L),
    fillCnt: res.fillCnt.slice(0, L),
    total: res.total,
    contradiction: res.contradiction,
  });
  return res;
}

function computeLine(clue, line, L, k) {
  const forced = lineRes.forced;
  const fillCnt = lineRes.fillCnt;
  lineRes.cached = false;
  work.lineSolves++; // hanya hitung komputasi DP nyata (cache miss), bukan cache hit
  for (let i = 0; i < L; i++) { forced[i] = 0; fillCnt[i] = 0; }
  lineRes.total = 0;
  lineRes.contradiction = false;
  if (k === 0) {
    for (let i = 0; i < L; i++) {
      if (line[i] === FILLED) { lineRes.contradiction = true; return lineRes; }
      if (line[i] === UNKNOWN) forced[i] = EMPTY;
    }
    lineRes.total = 1;
    return lineRes;
  }
  // Prefix sums untuk tes range O(1).
  fillPref[0] = 0;
  emptyPref[0] = 0;
  for (let i = 0; i < L; i++) {
    fillPref[i + 1] = fillPref[i] + (line[i] === FILLED ? 1 : 0);
    emptyPref[i + 1] = emptyPref[i] + (line[i] === EMPTY ? 1 : 0);
  }
  const rangeFilled = (a, b) => fillPref[b] - fillPref[a];
  const rangeEmpty = (a, b) => emptyPref[b] - emptyPref[a];
  const blockOK = (s, len) => rangeEmpty(s, s + len) === 0;
  const at = (b, p) => b * STRIDE + p;

  // pref[b][p]: b blok pertama muat dalam p sel pertama.
  pref[at(0, 0)] = 1;
  for (let p = 1; p <= L; p++) pref[at(0, p)] = (pref[at(0, p - 1)] === 1 && line[p - 1] !== FILLED) ? 1 : 0;
  for (let b = 1; b <= k; b++) {
    pref[at(b, 0)] = 0;
    const len = clue[b - 1];
    for (let p = 1; p <= L; p++) {
      let v = 0;
      if (line[p - 1] !== FILLED && pref[at(b, p - 1)] === 1) v = 1;
      // Blok b-1 di [p-len, p): sel sebelum blok (p-len-1) harus jadi separator
      // (tidak FILLED), kecuali blok pertama di awal baris.
      if (v === 0 && p >= len && blockOK(p - len, len)) {
        if (b === 1) v = pref[at(0, p - len)] === 1 ? 1 : 0;
        else if (p - len >= 1 && line[p - len - 1] !== FILLED && pref[at(b - 1, p - len - 1)] === 1) v = 1;
      }
      pref[at(b, p)] = v;
    }
  }
  // suff[b][p]: blok b..k-1 muat dalam sel p..L-1.
  for (let p = L; p >= 0; p--) suff[at(k, p)] = rangeFilled(p, L) === 0 ? 1 : 0;
  for (let b = k - 1; b >= 0; b--) {
    suff[at(b, L)] = 0;
    const len = clue[b];
    for (let p = L - 1; p >= 0; p--) {
      let v = 0;
      if (line[p] !== FILLED && suff[at(b, p + 1)] === 1) v = 1;
      if (v === 0 && p + len <= L && blockOK(p, len) &&
          (p + len === L || line[p + len] !== FILLED) &&
          suff[at(b + 1, Math.min(p + len + 1, L))] === 1) v = 1;
      suff[at(b, p)] = v;
    }
  }
  if (pref[at(k, L)] !== 1) { lineRes.contradiction = true; return lineRes; }

  // waysF / waysB: hitung placement (cap CAP) untuk heuristik branching.
  waysF[at(0, 0)] = 1;
  for (let p = 1; p <= L; p++) waysF[at(0, p)] = line[p - 1] !== FILLED ? waysF[at(0, p - 1)] : 0;
  for (let b = 1; b <= k; b++) {
    waysF[at(b, 0)] = 0;
    const len = clue[b - 1];
    for (let p = 1; p <= L; p++) {
      let v = line[p - 1] !== FILLED ? waysF[at(b, p - 1)] : 0;
      // Hitung placement: blok di [p-len, p) butuh separator sebelum blok (bila b >= 2).
      if (p >= len && blockOK(p - len, len)) {
        if (b === 1) v += waysF[at(0, p - len)];
        else if (p - len >= 1 && line[p - len - 1] !== FILLED) v += waysF[at(b - 1, p - len - 1)];
      }
      waysF[at(b, p)] = v;
    }
  }
  for (let p = L; p >= 0; p--) waysB[at(k, p)] = rangeFilled(p, L) === 0 ? 1 : 0;
  for (let b = k - 1; b >= 0; b--) {
    waysB[at(b, L)] = 0;
    const len = clue[b];
    for (let p = L - 1; p >= 0; p--) {
      let v = line[p] !== FILLED ? waysB[at(b, p + 1)] : 0;
      if (p + len <= L && blockOK(p, len) && (p + len === L || line[p + len] !== FILLED)) {
        v += waysB[at(b + 1, Math.min(p + len + 1, L))];
      }
      waysB[at(b, p)] = v;
    }
  }
  const total = waysF[at(k, L)];
  lineRes.total = total;

  // canFill per sel via difference array; fillCnt = jumlah placement berisi sel itu.
  for (let i = 0; i <= L; i++) diffFill[i] = 0;
  for (let b = 0; b < k; b++) {
    const len = clue[b];
    for (let s = 0; s + len <= L; s++) {
      if (!blockOK(s, len)) continue;
      if (s + len < L && line[s + len] === FILLED) continue;
      const after = suff[at(b + 1, Math.min(s + len + 1, L))];
      if (after !== 1) continue;
      // Awalan b blok harus muat sebelum s, dengan separator (bila b >= 1).
      let pre = 0;
      if (b === 0) pre = waysF[at(0, s)];
      else if (s >= 1 && line[s - 1] !== FILLED) pre = waysF[at(b, s - 1)];
      if (pre === 0) continue;
      const prod = pre * waysB[at(b + 1, Math.min(s + len + 1, L))];
      diffFill[s] += prod;
      diffFill[s + len] -= prod;
    }
  }
  let acc = 0;
  for (let c = 0; c < L; c++) {
    acc += diffFill[c];
    fillCnt[c] = acc;
  }
  // canEmpty + forced.
  for (let c = 0; c < L; c++) {
    let canEmpty = false;
    for (let b = 0; b <= k; b++) {
      if (pref[at(b, c)] === 1 && suff[at(b, c + 1)] === 1) { canEmpty = true; break; }
    }
    const canFill = fillCnt[c] > 0;
    if (line[c] === FILLED && !canFill) { lineRes.contradiction = true; return lineRes; }
    if (line[c] === EMPTY && !canEmpty) { lineRes.contradiction = true; return lineRes; }
    if (line[c] === UNKNOWN) {
      if (canFill && !canEmpty) forced[c] = FILLED;
      else if (canEmpty && !canFill) forced[c] = EMPTY;
      else if (!canFill && !canEmpty) { lineRes.contradiction = true; return lineRes; }
    }
  }
  return lineRes;
}

// ---- propagasi fixed-point + trail + verify + I/O ----
const work = { nodes: 0, lineSolves: 0 };
const LIMITS = { nodes: 30000, lineSolves: 400000 };

function makeWorkspace(puzzle) {
  const { w, h } = puzzle;
  return {
    w, h,
    grid: new Int8Array(w * h),
    trail: new Int32Array(w * h + 16),
    trailLen: 0,
    q: new Int32Array(h + w + 2 * w * h + 16),
    rowDirty: new Uint8Array(h),
    colDirty: new Uint8Array(w),
    seed2: new Int32Array(2),
    seedBuf: new Int32Array(2 * w * h + 16),
    rowDom: new Float64Array(h),
    colDom: new Float64Array(w),
    lineVer: new Int32Array(h + w),
    lineVerCached: new Int32Array(h + w).fill(-1),
    lineTotal: new Float64Array(h + w),
    lineFill: new Float64Array((h + w) * MAXL),
    probeA: new Int32Array(w * h),
    probeAv: new Int8Array(w * h),
    probeB: new Int32Array(w * h),
    probeBv: new Int8Array(w * h),
    inSet: new Uint8Array(w * h),
  };
}

function countUnknown(grid) {
  let n = 0;
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) n++;
  return n;
}

// Propagasi sampai fixed point. seed = null (semua line) atau array indeks line awal.
// Kembalikan 'solved' | 'stuck' | 'contradiction' | 'budget'.
// Perubahan sel dicatat di ws.trail (undo = set kembali UNKNOWN).
function propagate(puzzle, ws, seed) {
  const { w, h } = puzzle;
  const { grid, trail, q, rowDirty, colDirty } = ws;
  let qh = 0;
  let qt = 0;
  for (let i = 0; i < h; i++) rowDirty[i] = 0;
  for (let j = 0; j < w; j++) colDirty[j] = 0;
  if (seed) {
    for (let s = 0; s < seed.length; s++) {
      const li = seed[s];
      if (li < h) { if (!rowDirty[li]) { rowDirty[li] = 1; q[qt++] = li; } }
      else { const cj = li - h; if (!colDirty[cj]) { colDirty[cj] = 1; q[qt++] = li; } }
    }
  } else {
    for (let i = 0; i < h; i++) { rowDirty[i] = 1; q[qt++] = i; }
    for (let j = 0; j < w; j++) { colDirty[j] = 1; q[qt++] = h + j; }
  }
  let unknown = countUnknown(grid);
  while (qh < qt) {
    if (work.lineSolves >= LIMITS.lineSolves) return 'budget';
    const li = q[qh++];
    const isRow = li < h;
    const idx = isRow ? li : li - h;
    const clue = isRow ? puzzle.rows[idx] : puzzle.cols[idx];
    const L = isRow ? w : h;
    for (let i = 0; i < L; i++) lineBuf[i] = isRow ? grid[idx * w + i] : grid[i * w + idx];
    const r = solveLine(clue, lineBuf, L);
    if (r.contradiction) return 'contradiction';
    for (let i = 0; i < L; i++) {
      if (r.forced[i] === 0) continue;
      const gi = isRow ? idx * w + i : i * w + idx;
      if (grid[gi] !== UNKNOWN) continue;
      trail[ws.trailLen++] = gi;
      grid[gi] = r.forced[i];
      bumpCell(ws, gi);
      unknown--;
      if (isRow) {
        if (!colDirty[i]) { colDirty[i] = 1; q[qt++] = h + i; }
      } else {
        if (!rowDirty[i]) { rowDirty[i] = 1; q[qt++] = i; }
      }
    }
    if (isRow) rowDirty[idx] = 0; else colDirty[idx] = 0;
  }
  return unknown === 0 ? 'solved' : 'stuck';
}

function undoTo(ws, mark) {
  const { grid, trail } = ws;
  while (ws.trailLen > mark) {
    const gi = trail[--ws.trailLen];
    grid[gi] = UNKNOWN;
    bumpCell(ws, gi);
  }
}

// Naikkan versi line (row+col) yang berisi sel gi — membuat cache lineTotal basi.
function bumpCell(ws, gi) {
  ws.lineVer[Math.floor(gi / ws.w)]++;
  ws.lineVer[ws.h + (gi % ws.w)]++;
}

// Total placement + fillCnt per line, dengan cache versi (murah untuk line tak berubah).
// Kembalikan total; fillCnt dibaca dari ws.lineFill[li*MAXL + i].
function lineTotal(puzzle, ws, li) {
  if (ws.lineVerCached[li] === ws.lineVer[li]) return ws.lineTotal[li];
  const { w, h } = puzzle;
  const isRow = li < h;
  const idx = isRow ? li : li - h;
  const clue = isRow ? puzzle.rows[idx] : puzzle.cols[idx];
  const L = isRow ? w : h;
  for (let i = 0; i < L; i++) lineBuf[i] = isRow ? ws.grid[idx * w + i] : ws.grid[i * w + idx];
  const r = solveLine(clue, lineBuf, L);
  const base = li * MAXL;
  ws.lineTotal[li] = r.contradiction ? 0 : r.total;
  for (let i = 0; i < L; i++) ws.lineFill[base + i] = r.fillCnt[i];
  ws.lineVerCached[li] = ws.lineVer[li];
  return ws.lineTotal[li];
}

// Guard (c): verifikasi grid lengkap terhadap semua clue sebelum tulis.
function verifyGrid(puzzle, grid) {
  const { w, h } = puzzle;
  const clueOf = (cells) => {
    const out = [];
    let run = 0;
    for (let i = 0; i < cells.length; i++) {
      if (cells[i] === FILLED) run++;
      else if (run > 0) { out.push(run); run = 0; }
    }
    if (run > 0) out.push(run);
    return out;
  };
  const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < h; y++) {
    const row = [];
    for (let x = 0; x < w; x++) row.push(grid[y * w + x]);
    if (!same(clueOf(row), puzzle.rows[y])) return false;
  }
  for (let x = 0; x < w; x++) {
    const col = [];
    for (let y = 0; y < h; y++) col.push(grid[y * w + x]);
    if (!same(clueOf(col), puzzle.cols[x])) return false;
  }
  return true;
}

function gridText(puzzle, grid) {
  const { w, h } = puzzle;
  const lines = [];
  for (let y = 0; y < h; y++) {
    let s = '';
    for (let x = 0; x < w; x++) s += grid[y * w + x] === FILLED ? '#' : '.';
    lines.push(s);
  }
  return lines.join('\n') + '\n';
}

// Tahap 1: lineSolve saja (tanpa probing / DFS). Dipakai untuk uji 0/10.
function solveLineOnly(puzzle, ws) {
  const st = propagate(puzzle, ws);
  return st === 'solved';
}

function main() {
  const IN = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const OUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  const ids = readdirSync(IN).sort();
  const puzzles = [];
  for (const id of ids) {
    try {
      const text = readFileSync(join(IN, id, 'puzzle.txt'), 'utf8');
      const p = parsePuzzle(text, id);
      puzzles.push({ id, p });
    } catch (e) {
      console.error('skip ' + id + ': ' + e.message);
    }
  }
  // Jadwal: kecil dulu (ukuran naik).
  puzzles.sort((a, b) => (a.p.w * a.p.h) - (b.p.w * b.p.h));
  let poolBonus = 0; // sisa budget node puzzle kecil ditransfer ke puzzle besar
  const stats = [];
  for (const { id, p } of puzzles) {
    const ws = makeWorkspace(p);
    const tierCap = tierNodeCap(p);
    const globalLeft = LIMITS.nodes - work.nodes;
    // Raksasa (sisi > 50) TIDAK dapat bonus transfer — fail-fast 2.000 node.
    const isGiant = Math.max(p.w, p.h) > 50;
    const nodeCap = isGiant
      ? work.nodes + Math.min(2000, Math.max(0, globalLeft))
      : work.nodes + Math.min(tierCap + poolBonus, Math.max(0, globalLeft));
    const n0 = work.nodes;
    const l0 = work.lineSolves;
    const solved = solveFull(p, ws, nodeCap);
    const usedNodes = work.nodes - n0;
    poolBonus += Math.max(0, tierCap - usedNodes);
    const ok = solved && verifyGrid(p, ws.grid);
    stats.push({ id, solved: ok, nodes: usedNodes, lineSolves: work.lineSolves - l0, probeUnknown: diag.probeUnknown, probeLineSolves: diag.probeLineSolves, probePasses: diag.probePasses });
    const text = gridText(p, ws.grid);
    mkdirSync(join(OUT, id), { recursive: true });
    writeFileSync(join(OUT, id, 'solution.txt'), text);
  }
  console.error(JSON.stringify({ stats, totalNodes: work.nodes, totalLineSolves: work.lineSolves }));
}

// ---- probing penuh (fixpoint) + abort progres (tahap 2 v3) ----
const PROBE_WORK_MAX = 100000; // backstop probing per puzzle (line solve, counter kami)
// Diagnostik per puzzle (diisi solveFull, dibaca main() untuk stats).
const diag = { probeUnknown: -1, probeLineSolves: 0, probePasses: 0 };

// Salin segmen trail [mark, trailLen) ke scratch (idx + nilai saat ini).
function snapshotTrail(ws, mark, outIdx, outVal) {
  const { grid, trail } = ws;
  let n = 0;
  for (let i = mark; i < ws.trailLen; i++) {
    outIdx[n] = trail[i];
    outVal[n] = grid[trail[i]];
    n++;
  }
  return n;
}

// Satu trial: set sel gi ke val, propagasi (seed baris+kolom sel itu).
function trialCell(puzzle, ws, gi, val) {
  const { w } = puzzle;
  const y = Math.floor(gi / w);
  const x = gi % w;
  ws.trail[ws.trailLen++] = gi;
  ws.grid[gi] = val;
  bumpCell(ws, gi);
  return propagate(puzzle, ws, [y, puzzle.h + x]);
}

// Probing penuh: loop pass atas SEMUA sel unknown sampai satu pass penuh tidak
// bergerak. Per sel: trial FILLED dan EMPTY; nilai yang kontradiksi dicoret
// (set lawannya); sel yang disepakati kedua trial di-set. Setelah tiap pass:
// abort kalau sel terselesaikan <2% dari unknown di awal pass (aturan progres);
// cap kerja PROBE_WORK_MAX hanya backstop. Kembalikan
// 'solved' | 'stuck' | 'contradiction' | 'budget'.
function probeFull(puzzle, ws) {
  const { w, h } = puzzle;
  const work0 = work.lineSolves;
  let passes = 0;
  while (true) {
    if (work.lineSolves - work0 >= PROBE_WORK_MAX) return 'stuck';
    const unknown0 = countUnknown(ws.grid);
    if (unknown0 === 0) return 'solved';
    passes++;
    diag.probePasses = passes;
    for (let gi = 0; gi < w * h; gi++) {
      if (ws.grid[gi] !== UNKNOWN) continue;
      if (work.lineSolves - work0 >= PROBE_WORK_MAX) return 'stuck';
      const y = Math.floor(gi / w);
      const x = gi % w;
      // Trial FILLED.
      let mark = ws.trailLen;
      const stF = trialCell(puzzle, ws, gi, FILLED);
      if (stF === 'budget') { undoTo(ws, mark); return 'budget'; }
      if (stF === 'solved') return 'solved';
      let forcedVal = 0;
      let nA = 0;
      if (stF === 'contradiction') forcedVal = EMPTY;
      else nA = snapshotTrail(ws, mark, ws.probeA, ws.probeAv);
      undoTo(ws, mark);
      if (forcedVal !== 0) {
        ws.trail[ws.trailLen++] = gi;
        ws.grid[gi] = forcedVal;
        bumpCell(ws, gi);
        const st = propagate(puzzle, ws, [y, h + x]);
        if (st === 'solved') return 'solved';
        if (st === 'budget') return 'budget';
        if (st === 'contradiction') return 'contradiction';
        continue;
      }
      // Trial EMPTY.
      mark = ws.trailLen;
      const stE = trialCell(puzzle, ws, gi, EMPTY);
      if (stE === 'budget') { undoTo(ws, mark); return 'budget'; }
      if (stE === 'solved') return 'solved';
      if (stE === 'contradiction') {
        undoTo(ws, mark);
        ws.trail[ws.trailLen++] = gi;
        ws.grid[gi] = FILLED;
        bumpCell(ws, gi);
        const st = propagate(puzzle, ws, [y, h + x]);
        if (st === 'solved') return 'solved';
        if (st === 'budget') return 'budget';
        if (st === 'contradiction') return 'contradiction';
        continue;
      }
      const nB = snapshotTrail(ws, mark, ws.probeB, ws.probeBv);
      undoTo(ws, mark);
      // Kesepakatan kedua trial -> paksa di grid utama.
      // Tandai sel trial A di inSet (nilai 1/2; 0 = tidak ditandai), lalu cek B.
      for (let i = 0; i < nA; i++) ws.inSet[ws.probeA[i]] = ws.probeAv[i];
      let agreed = 0;
      for (let j = 0; j < nB; j++) {
        const idx = ws.probeB[j];
        if (ws.inSet[idx] === ws.probeBv[j] && ws.grid[idx] === UNKNOWN) {
          ws.trail[ws.trailLen++] = idx;
          ws.grid[idx] = ws.probeBv[j];
          bumpCell(ws, idx);
          agreed++;
        }
      }
      for (let i = 0; i < nA; i++) ws.inSet[ws.probeA[i]] = 0;
      if (agreed > 0) {
        const st = propagate(puzzle, ws, null);
        if (st === 'solved') return 'solved';
        if (st === 'budget') return 'budget';
        if (st === 'contradiction') return 'contradiction';
      }
    }
    // Akhir pass: ukur progres.
    const unknown1 = countUnknown(ws.grid);
    const settled = unknown0 - unknown1;
    if (settled === 0) return 'stuck';
    if (settled < 0.02 * unknown0) return 'stuck'; // abort progres
    const st = propagate(puzzle, ws, null);
    if (st === 'solved') return 'solved';
    if (st === 'budget') return 'budget';
    if (st === 'contradiction') return 'contradiction';
  }
}

// Tahap 2: lineSolve + probing penuh.
function solveWithProbe(puzzle, ws) {
  let st = propagate(puzzle, ws, null);
  if (st === 'solved') return true;
  if (st !== 'stuck') return false;
  st = probeFull(puzzle, ws);
  return st === 'solved';
}

main();

// ---- DFS bersarang dengan trail + stack eksplisit (tahap 3) ----

// Undo sampai mark, kumpulkan line yang terpengaruh ke seedBuf. Kembalikan jumlah seed.
function undoToSeed(ws, mark) {
  const { grid, trail, seedBuf, w, h } = ws;
  let n = 0;
  while (ws.trailLen > mark) {
    const gi = trail[--ws.trailLen];
    grid[gi] = UNKNOWN;
    bumpCell(ws, gi);
    seedBuf[n++] = Math.floor(gi / w);
    seedBuf[n++] = h + (gi % w);
  }
  return n;
}

// Pilih sel cabang: line (row/col) dengan domain terkecil >1; di dalamnya sel dengan
// p paling dekat 0,5 (entropi tertinggi); tie-break perpotongan domain kecil + indeks.
// Kembalikan {cell, firstVal} atau null bila tidak ada sel unknown.
function pickBranch(puzzle, ws) {
  const { w, h } = puzzle;
  const { grid, rowDom, colDom } = ws;
  // Domain tiap line (cache versi: murah untuk line yang tidak berubah).
  for (let y = 0; y < h; y++) rowDom[y] = lineTotal(puzzle, ws, y);
  for (let x = 0; x < w; x++) colDom[x] = lineTotal(puzzle, ws, h + x);
  // Line dengan domain terkecil >1.
  let bestLine = -1; // < h: row, >= h: col (h + x)
  let bestDom = Infinity;
  for (let y = 0; y < h; y++) {
    if (rowDom[y] > 1 && rowDom[y] < bestDom) { bestDom = rowDom[y]; bestLine = y; }
  }
  for (let x = 0; x < w; x++) {
    if (colDom[x] > 1 && colDom[x] < bestDom) { bestDom = colDom[x]; bestLine = h + x; }
  }
  if (bestLine < 0) return null;
  const isRow = bestLine < h;
  const idx = isRow ? bestLine : bestLine - h;
  const L = isRow ? w : h;
  const total = ws.lineTotal[bestLine];
  if (total <= 1) return null;
  const base = bestLine * MAXL;
  let bestCell = -1;
  let bestScore = Infinity; // |p-0.5| terkecil
  let bestTie = Infinity;
  for (let i = 0; i < L; i++) {
    const gi = isRow ? idx * w + i : i * w + idx;
    if (grid[gi] !== UNKNOWN) continue;
    const p = ws.lineFill[base + i] / total;
    const score = Math.abs(p - 0.5);
    const otherDom = isRow ? colDom[i] : rowDom[i];
    const tie = otherDom > 1 ? otherDom : Infinity;
    if (score < bestScore - 1e-12 || (Math.abs(score - bestScore) <= 1e-12 && tie < bestTie)) {
      bestScore = score;
      bestTie = tie;
      bestCell = gi;
    }
  }
  if (bestCell < 0) return null;
  // Ordering nilai by frekuensi: coba nilai yang lebih sering dulu.
  const cellPos = isRow ? bestCell % w : Math.floor(bestCell / w);
  const pCell = ws.lineFill[base + cellPos] / total;
  const firstVal = pCell >= 0.5 ? FILLED : EMPTY;
  return { cell: bestCell, firstVal };
}

function seedOfCell(ws, gi) {
  ws.seed2[0] = Math.floor(gi / ws.w);
  ws.seed2[1] = ws.h + (gi % ws.w);
  return ws.seed2;
}

// DFS iteratif. Grid sudah di-propagate (stuck). nodeCap = batas node puzzle ini.
// Kembalikan 'solved' | 'stuck' | 'budget'.
function dfs(puzzle, ws, nodeCap) {
  const frames = []; // {mark, cell, val, flipped, depth}
  let depth = 0;
  while (true) {
    if (work.nodes >= nodeCap || work.nodes >= LIMITS.nodes) return 'budget';
    const pick = pickBranch(puzzle, ws);
    if (!pick) return 'stuck';
    work.nodes++;
    const mark = ws.trailLen;
    // Nilai pertama.
    ws.trail[ws.trailLen++] = pick.cell;
    ws.grid[pick.cell] = pick.firstVal;
    bumpCell(ws, pick.cell);
    let st = propagate(puzzle, ws, seedOfCell(ws, pick.cell));
    if (st === 'solved') return 'solved';
    if (st === 'budget') return 'budget';
    if (st === 'stuck') {
      frames.push({ mark, cell: pick.cell, val: pick.firstVal, flipped: false, depth });
      depth++;
      continue;
    }
    // Kontradiksi: coba nilai kedua.
    undoTo(ws, mark);
    const secondVal = pick.firstVal === FILLED ? EMPTY : FILLED;
    ws.trail[ws.trailLen++] = pick.cell;
    ws.grid[pick.cell] = secondVal;
    bumpCell(ws, pick.cell);
    st = propagate(puzzle, ws, seedOfCell(ws, pick.cell));
    if (st === 'solved') return 'solved';
    if (st === 'budget') return 'budget';
    if (st === 'stuck') {
      frames.push({ mark, cell: pick.cell, val: secondVal, flipped: true, depth });
      depth++;
      continue;
    }
    // Kedua nilai kontradiksi -> backtrack.
    undoTo(ws, mark);
    const bs = backtrack(puzzle, ws, frames);
    if (bs === 'solved') return 'solved';
    if (bs === 'budget') return 'budget';
    if (bs === 'exhausted') return 'stuck';
    depth = bs.depth;
  }
}

// Cap node per puzzle by tier ukuran (sisi terpanjang).
function tierNodeCap(puzzle) {
  const s = Math.max(puzzle.w, puzzle.h);
  if (s <= 25) return 300;
  if (s <= 30) return 800;
  if (s <= 50) return 2500;
  return 2000; // raksasa: fail-fast
}

// Solve penuh: propagate -> probing penuh -> DFS. nodeCap sudah termasuk bonus transfer.
function solveFull(puzzle, ws, nodeCap) {
  diag.probeUnknown = -1;
  diag.probeLineSolves = 0;
  diag.probePasses = 0;
  let st = propagate(puzzle, ws, null);
  if (st === 'solved') return true;
  if (st !== 'stuck') return false;
  const lProbe0 = work.lineSolves;
  st = probeFull(puzzle, ws);
  diag.probeUnknown = countUnknown(ws.grid);
  diag.probeLineSolves = work.lineSolves - lProbe0;
  if (st === 'solved') return true;
  if (st !== 'stuck') return false;
  st = dfs(puzzle, ws, nodeCap);
  return st === 'solved';
}

// ---- backtrack helper ----

// Backtrack kronologis: pop frame, flip nilai yang belum dicoba.
// Kembalikan 'solved' | 'budget' | 'exhausted' | {depth}.
function backtrack(puzzle, ws, frames) {
  while (frames.length > 0) {
    const fr = frames.pop();
    undoTo(ws, fr.mark);
    if (!fr.flipped) {
      const other = fr.val === FILLED ? EMPTY : FILLED;
      ws.trail[ws.trailLen++] = fr.cell;
      ws.grid[fr.cell] = other;
      bumpCell(ws, fr.cell);
      const st = propagate(puzzle, ws, seedOfCell(ws, fr.cell));
      if (st === 'solved') return 'solved';
      if (st === 'budget') return 'budget';
      if (st === 'stuck') {
        frames.push({ mark: fr.mark, cell: fr.cell, val: other, flipped: true, depth: fr.depth });
        return { depth: fr.depth + 1 };
      }
      undoTo(ws, fr.mark);
    }
  }
  return 'exhausted';
}


