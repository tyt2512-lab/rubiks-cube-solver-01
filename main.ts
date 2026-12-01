// Rubik's Cube solver: Herbert Kociemba's two-phase algorithm, implemented from
// scratch in this file. One program answers a whole set: it reads
// /input/<id>/cube.txt (a 54-letter facelet string, Kociemba's order, faces
// U, R, F, D, L, B) and writes /output/<id>/solution.txt (moves separated by
// white space, half-turn metric). It searches for the SHORTEST two-phase
// solution it can find inside a fixed node budget, so the answer is short as
// well as correct, and deterministic: the search is budgeted by nodes counted,
// never by the wall clock, so two runs write the same bytes.
//
// Phase 1 drives the cube into the subgroup G1 (every corner and edge
// oriented, the four middle-layer edges in the middle layer) with an IDA*
// search over three coordinates (corner twist, edge flip, middle-slice
// position). Phase 2 solves inside G1 with an IDA* search over three more
// coordinates (corner permutation, U/D edge permutation, middle edge
// permutation). All move tables and pruning tables are built at start-up by
// breadth-first search from the solved cube, so the file ships no lookup
// data at all.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------------------
// The cubie model. Faces U=0, R=1, F=2, D=3, L=4, B=5. Corners URF=0, UFL=1,
// ULB=2, UBR=3, DFR=4, DLF=5, DBL=6, DRB=7. Edges UR=0, UF=1, UL=2, UB=3,
// DR=4, DF=5, DL=6, DB=7, FR=8, FL=9, BL=10, BR=11. A cube state is cp/co
// (which corner sits at each corner position, and its twist 0..2) and ep/eo
// (which edge sits at each edge position, and its flip 0..1). A move is a
// face number times 3 plus a power: 0 a quarter turn, 1 a half turn, 2 a
// counter-quarter turn, clockwise as the face is seen from outside.
//
// The six quarter turns below are the standard Kociemba tables: each lists,
// for every position, which cubie moves there and how much it twists or
// flips. cp[to] is the corner that ends up at position `to`; co[to] the
// twist it gains there; ep/eo likewise for edges.
const FACES = 'URFDLB';
const BASIC_CP = [
  [3, 0, 1, 2, 4, 5, 6, 7],
  [4, 1, 2, 0, 7, 5, 6, 3],
  [1, 5, 2, 3, 0, 4, 6, 7],
  [0, 1, 2, 3, 5, 6, 7, 4],
  [0, 2, 6, 3, 4, 1, 5, 7],
  [0, 1, 3, 7, 4, 5, 2, 6],
];
const BASIC_CO = [
  [0, 0, 0, 0, 0, 0, 0, 0],
  [2, 0, 0, 1, 1, 0, 0, 2],
  [1, 2, 0, 0, 2, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 2, 0, 0, 2, 1, 0],
  [0, 0, 1, 2, 0, 0, 2, 1],
];
const BASIC_EP = [
  [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11],
  [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0],
  [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11],
  [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11],
  [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11],
  [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7],
];
const BASIC_EO = [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1],
];

// The 18 moves as cubie objects, built by composing the quarter turns.
const MOVES = [];
for (let f = 0; f < 6; f++) {
  let cp = [0, 1, 2, 3, 4, 5, 6, 7];
  let co = [0, 0, 0, 0, 0, 0, 0, 0];
  let ep = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
  let eo = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
  for (let p = 0; p < 3; p++) {
    const ncp = new Array(8);
    const nco = new Array(8);
    const nep = new Array(12);
    const neo = new Array(12);
    for (let to = 0; to < 8; to++) {
      const from = BASIC_CP[f][to];
      ncp[to] = cp[from];
      nco[to] = (co[from] + BASIC_CO[f][to]) % 3;
    }
    for (let to = 0; to < 12; to++) {
      const from = BASIC_EP[f][to];
      nep[to] = ep[from];
      neo[to] = (eo[from] + BASIC_EO[f][to]) % 2;
    }
    cp = ncp; co = nco; ep = nep; eo = neo;
    MOVES.push({ cp: cp.slice(), co: co.slice(), ep: ep.slice(), eo: eo.slice() });
  }
}

const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

// A cube state. multiply(m) applies move m on the right: the state first,
// then the move.
class Cube {
  constructor(cp, co, ep, eo) {
    this.cp = cp ?? [0, 1, 2, 3, 4, 5, 6, 7];
    this.co = co ?? [0, 0, 0, 0, 0, 0, 0, 0];
    this.ep = ep ?? [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
    this.eo = eo ?? [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
  }
  clone() {
    return new Cube(this.cp.slice(), this.co.slice(), this.ep.slice(), this.eo.slice());
  }
  multiply(m) {
    const mv = MOVES[m];
    const cp = new Array(8);
    const co = new Array(8);
    const ep = new Array(12);
    const eo = new Array(12);
    for (let to = 0; to < 8; to++) {
      const from = mv.cp[to];
      cp[to] = this.cp[from];
      co[to] = (this.co[from] + mv.co[to]) % 3;
    }
    for (let to = 0; to < 12; to++) {
      const from = mv.ep[to];
      ep[to] = this.ep[from];
      eo[to] = (this.eo[from] + mv.eo[to]) % 2;
    }
    this.cp = cp; this.co = co; this.ep = ep; this.eo = eo;
    return this;
  }
  apply(moves) {
    for (const m of moves) this.multiply(m);
    return this;
  }
  isSolved() {
    for (let i = 0; i < 8; i++) if (this.cp[i] !== i || this.co[i] !== 0) return false;
    for (let i = 0; i < 12; i++) if (this.ep[i] !== i || this.eo[i] !== 0) return false;
    return true;
  }
}

// Facelet tables: for each corner position, the three facelet indexes (0-based)
// that name it, in the order U/D first, then the two side faces; for each edge
// position, its two facelet indexes. Facelet index = 9 * face + (number - 1)
// with faces in U, R, F, D, L, B order, each face read row by row as seen from
// outside with U up (F at the bottom of U's picture, F at the top of D's).
const CORNER_FACELET = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EDGE_FACELET = [
  [5, 10], [7, 19], [3, 37], [1, 46],
  [32, 16], [28, 25], [30, 43], [34, 52],
  [23, 12], [21, 41], [50, 39], [48, 14],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

// The cube a 54-letter facelet string names, or null when it names no cube.
function cubeFromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const c = new Cube();
  const seenC = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    c.cp[i] = j;
    c.co[i] = ori;
  }
  const seenE = new Set();
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]];
    const b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) {
      j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a);
      o = 1;
    }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    c.ep[i] = j;
    c.eo[i] = o;
  }
  if (cubeToFacelets(c) !== s) return null;
  return c;
}

// The facelet string a cube state names.
function cubeToFacelets(c) {
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++) out[CORNER_FACELET[i][(n + c.co[i]) % 3]] = CORNER_COLOR[c.cp[i]][n];
  for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++) out[EDGE_FACELET[i][(n + c.eo[i]) % 2]] = EDGE_COLOR[c.ep[i]][n];
  return out.join('');
}

// ---------------------------------------------------------------------------
// Coordinates. A coordinate packs one aspect of a cube into a small number,
// and a move table tells how every move changes that number, so the search
// never touches facelets at all.
//
//   twist  0..2186  corner orientation, base 3 over the first seven corners
//   flip   0..2047  edge orientation, base 2 over the first eleven edges
//   slice  0..494   where the four middle-layer edges sit, colex rank of the
//                   sorted list of their positions
//   corn   0..40319 corner permutation, Lehmer code of cp
//   udEdge 0..40319 permutation of the eight U/D edges, Lehmer code
//   mid    0..23    permutation of the four middle edges, Lehmer code
//
// Applying a move to a coordinate: decode it into a small cubie fragment,
// apply the move's cubie tables, encode the result back. The middle-edge
// coordinate only tracks positions, so any representative arrangement of the
// four middle edges gives the same answer.

const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320, 362880, 3628800, 39916800, 479001600];
const BINOM = [];
for (let n = 0; n < 13; n++) {
  BINOM[n] = [];
  for (let k = 0; k < 5; k++) BINOM[n][k] = k > n ? 0 : FACT[n] / (FACT[k] * FACT[n - k]);
}

// A full edge permutation from a list of the four middle-edge positions: the
// middle edges 8..11 sit at those positions, the U/D edges 0..7 fill the rest
// in order. Which middle edge sits where does not matter for the coordinate.
function epFromSlicePos(pos) {
  const ep = new Array(12);
  for (let i = 0; i < 4; i++) ep[pos[i]] = 8 + i;
  for (let i = 0, next = 0; i < 12; i++) if (ep[i] === undefined) ep[i] = next++;
  return ep;
}

function lehmerEncode(p) {
  let idx = 0;
  for (let i = 0; i < p.length; i++) {
    let smaller = 0;
    for (let j = i + 1; j < p.length; j++) if (p[j] < p[i]) smaller++;
    idx += smaller * FACT[p.length - 1 - i];
  }
  return idx;
}
function lehmerDecode(idx, n) {
  const pool = [];
  for (let i = 0; i < n; i++) pool.push(i);
  const p = [];
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const k = (idx / f) | 0;
    idx %= f;
    p.push(pool.splice(k, 1)[0]);
  }
  return p;
}

function twistOf(co) {
  let t = 0;
  for (let i = 0; i < 7; i++) t = t * 3 + co[i];
  return t;
}
function twistDecode(t) {
  const co = new Array(8).fill(0);
  let sum = 0;
  for (let i = 6; i >= 0; i--) { co[i] = t % 3; sum += co[i]; t = (t / 3) | 0; }
  co[7] = (3 - (sum % 3)) % 3;
  return co;
}
function flipOf(eo) {
  let f = 0;
  for (let i = 0; i < 11; i++) f = f * 2 + eo[i];
  return f;
}
function flipDecode(f) {
  const eo = new Array(12).fill(0);
  let sum = 0;
  for (let i = 10; i >= 0; i--) { eo[i] = f % 2; sum += eo[i]; f = (f / 2) | 0; }
  eo[11] = sum % 2;
  return eo;
}
function sliceOf(ep) {
  const pos = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) pos.push(i);
  let r = 0;
  for (let i = 0; i < 4; i++) r += BINOM[pos[i]][i + 1];
  return r;
}
function sliceDecode(r) {
  const pos = [];
  for (let i = 3; i >= 0; i--) {
    let p = 0;
    while (BINOM[p + 1][i + 1] <= r) p++;
    pos.unshift(p);
    r -= BINOM[p][i + 1];
  }
  return pos;
}

const SOLVED_SLICE = sliceOf([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]);

// Move tables: moveTwist[t][m] is the twist after move m, and so on. Built
// once, by hand, from the cubie tables above.
function buildMoveTable(size, decode, encode, apply) {
  const table = new Array(size);
  for (let s = 0; s < size; s++) {
    const row = new Array(18);
    for (let m = 0; m < 18; m++) row[m] = encode(apply(decode(s), MOVES[m]));
    table[s] = row;
  }
  return table;
}

const twistMove = buildMoveTable(2187, twistDecode, twistOf, (co, mv) => {
  const out = new Array(8);
  for (let to = 0; to < 8; to++) out[to] = (co[mv.cp[to]] + mv.co[to]) % 3;
  return out;
});
const flipMove = buildMoveTable(2048, flipDecode, flipOf, (eo, mv) => {
  const out = new Array(12);
  for (let to = 0; to < 12; to++) out[to] = (eo[mv.ep[to]] + mv.eo[to]) % 2;
  return out;
});
const sliceMove = buildMoveTable(495, sliceDecode, (pos) => sliceOf(epFromSlicePos(pos)), (pos, mv) => {
  const ep = epFromSlicePos(pos);
  const out = new Array(12);
  for (let to = 0; to < 12; to++) out[to] = ep[mv.ep[to]];
  const np = [];
  for (let i = 0; i < 12; i++) if (out[i] >= 8) np.push(i);
  return np;
});

// Phase 2 uses only the ten moves that keep the cube inside G1: every turn
// of U and D (they never disturb orientation or the middle layer) and the
// half turns of R, L, F and B (a half turn twists nothing and leaves the
// middle edges in place).
const P2_MOVES = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];

const cornMove = buildMoveTable(40320, (i) => lehmerDecode(i, 8), lehmerEncode, (cp, mv) => {
  const out = new Array(8);
  for (let to = 0; to < 8; to++) out[to] = cp[mv.cp[to]];
  return out;
});
const udMove = buildMoveTable(40320, (i) => {
  const ud = lehmerDecode(i, 8);
  const ep = ud.concat([8, 9, 10, 11]);
  return ep;
}, (ep) => lehmerEncode(ep.slice(0, 8)), (ep, mv) => {
  const out = new Array(12);
  for (let to = 0; to < 12; to++) out[to] = ep[mv.ep[to]];
  return out;
});
const midMove = buildMoveTable(24, (i) => {
  const mid = lehmerDecode(i, 4).map((v) => v + 8);
  return [0, 1, 2, 3, 4, 5, 6, 7].concat(mid);
}, (ep) => lehmerEncode(ep.slice(8, 12).map((v) => v - 8)), (ep, mv) => {
  const out = new Array(12);
  for (let to = 0; to < 12; to++) out[to] = ep[mv.ep[to]];
  return out;
});

// Pruning tables: the fewest moves that can reach each coordinate from the
// solved one, found by breadth-first search. A zero in the solved slot, and
// -1 anywhere the search never reached (which never happens here).
function buildPrun(moveTable, size, solved) {
  const prun = new Int8Array(size).fill(-1);
  prun[solved] = 0;
  const queue = [solved];
  let head = 0;
  while (head < queue.length) {
    const s = queue[head++];
    const d = prun[s];
    const row = moveTable[s];
    for (let m = 0; m < row.length; m++) {
      const t = row[m];
      if (prun[t] === -1) { prun[t] = d + 1; queue.push(t); }
    }
  }
  return prun;
}

const twistPrun = buildPrun(twistMove, 2187, 0);
const flipPrun = buildPrun(flipMove, 2048, 0);
const slicePrun = buildPrun(sliceMove, 495, SOLVED_SLICE);
const cornPrun = buildPrun(cornMove.map((row) => P2_MOVES.map((m) => row[m])), 40320, 0);
const udPrun = buildPrun(udMove.map((row) => P2_MOVES.map((m) => row[m])), 40320, 0);
const midPrun = buildPrun(midMove.map((row) => P2_MOVES.map((m) => row[m])), 24, 0);

// Paired phase-1 pruning: (twist, slice) and (flip, slice) together. One
// coordinate on its own understates the work left, because putting the twist
// right and the middle edges right together costs more than either alone.
// A pair table is the fewest moves that can fix both at once, found by the
// same breadth-first search over the paired coordinate (twist * 495 + slice,
// flip * 495 + slice), so it prunes far harder than the three single tables.
// The pair that is furthest from solved is the phase-1 lower bound.
function buildPairPrun(coordSize, coordMove) {
  const size = coordSize * 495;
  const prun = new Int8Array(size).fill(-1);
  const solved = SOLVED_SLICE;
  prun[solved] = 0;
  const queue = new Int32Array(size);
  let head = 0;
  let tail = 0;
  queue[tail++] = solved;
  while (head < tail) {
    const s = queue[head++];
    const d = prun[s];
    const coord = (s / 495) | 0;
    const slice = s % 495;
    const crow = coordMove[coord];
    const srow = sliceMove[slice];
    for (let m = 0; m < 18; m++) {
      const t = crow[m] * 495 + srow[m];
      if (prun[t] === -1) { prun[t] = d + 1; queue[tail++] = t; }
    }
  }
  return prun;
}
const sliceTwistPrun = buildPairPrun(2187, twistMove);
const sliceFlipPrun = buildPairPrun(2048, flipMove);

// Paired phase-2 pruning: (corner permutation, middle edges) and (U/D edge
// permutation, middle edges) together, over the ten phase-2 moves. One
// coordinate on its own understates the work left, because putting the
// corners right and the middle edges right together costs more than either
// alone. Same breadth-first search over the paired coordinate
// (permutation * 24 + middle), starting from the solved pair.
function buildPairPrun2(coordSize, coordMove) {
  const size = coordSize * 24;
  const prun = new Int8Array(size).fill(-1);
  prun[0] = 0;
  const queue = new Int32Array(size);
  let head = 0;
  let tail = 0;
  queue[tail++] = 0;
  while (head < tail) {
    const s = queue[head++];
    const d = prun[s];
    const coord = (s / 24) | 0;
    const mid = s % 24;
    const crow = coordMove[coord];
    const mrow = midMove[mid];
    for (let k = 0; k < 10; k++) {
      const m = P2_MOVES[k];
      const t = crow[m] * 24 + mrow[m];
      if (prun[t] === -1) { prun[t] = d + 1; queue[tail++] = t; }
    }
  }
  return prun;
}
const cornMidPrun = buildPairPrun2(40320, cornMove);
const udMidPrun = buildPairPrun2(40320, udMove);

// ---------------------------------------------------------------------------
// The search. Two depth-first searches, both guided by the pruning tables as
// admissible heuristics (a table entry is the fewest moves that can fix that
// one coordinate, so it never overstates what is left). Two move-order rules
// keep the tree small without ever losing a solution: never turn the same face
// twice in a row, and for two opposite faces only ever take them in increasing
// face order (opposite turns commute, so any sequence can be reordered into
// that shape without changing its length or its result).
//
// Phase 1 is tried at increasing depths, driving the cube into the subgroup
// G1 (every corner and edge oriented, the four middle-layer edges in the
// middle layer). At each phase-1 answer, phase 2 is tried at increasing
// depths from its own lower bound, inside the moves left before the best
// answer so far. The search keeps the shortest answer it finds and goes on
// looking for shorter ones until its node budget is spent, so the answer
// improves the longer it runs. The budget is counted in search nodes, never
// in seconds: the same input always costs the same nodes, so the answer is
// the same on every run.

const IS_P2_MOVE = new Uint8Array(18);
for (const m of P2_MOVES) IS_P2_MOVE[m] = 1;

let nodeCount = 0;
let nodeLimit = 0;
let aborted = false;
const path = new Array(64);
let startCube = null;
let bestPath = null;
let bestLen = 23;

// Phase 2: an exact-depth search for a solution of `togo` moves from the
// coordinates (ci, ui, mi). Returns true when one is found, leaving it in
// path[depth .. depth + togo - 1].
function phase2(depth, togo, ci, ui, mi, lastFace) {
  if (aborted) return false;
  if (++nodeCount > nodeLimit) { aborted = true; return false; }
  if (togo === 0) return ci === 0 && ui === 0 && mi === 0;
  if (Math.max(cornMidPrun[ci * 24 + mi], udMidPrun[ui * 24 + mi]) > togo) return false;
  for (let k = 0; k < 10; k++) {
    const m = P2_MOVES[k];
    const face = (m / 3) | 0;
    if (face === lastFace) continue;
    if (lastFace >= 0 && face === (lastFace ^ 3) && face < lastFace) continue;
    path[depth] = m;
    if (phase2(depth + 1, togo - 1, cornMove[ci][m], udMove[ui][m], midMove[mi][m], face)) return true;
    if (aborted) return false;
  }
  return false;
}

// Phase 2 from a phase-1 answer of length d1: try depths from the lower bound
// upward, but only while the total stays shorter than the best answer so far.
function startPhase2(d1) {
  const cube = startCube.clone();
  for (let i = 0; i < d1; i++) cube.multiply(path[i]);
  const ci = lehmerEncode(cube.cp);
  const ui = lehmerEncode(cube.ep.slice(0, 8));
  const mi = lehmerEncode(cube.ep.slice(8, 12).map((v) => v - 8));
  const d2min = Math.max(cornMidPrun[ci * 24 + mi], udMidPrun[ui * 24 + mi]);
  const lastFace = d1 === 0 ? -1 : (path[d1 - 1] / 3) | 0;
  for (let d2 = d2min; d1 + d2 < bestLen && d2 <= 18; d2++) {
    if (phase2(d1, d2, ci, ui, mi, lastFace)) {
      bestPath = path.slice(0, d1 + d2);
      bestLen = d1 + d2;
      return;
    }
    if (aborted) return;
  }
}

// Phase 1: an exact-depth search for a sequence of `togo` moves into G1.
// At each answer, phase 2 is tried; the search then carries on, because a
// later phase-1 answer may lead to a shorter total.
function phase1(depth, togo, tw, fl, sl, lastFace) {
  if (aborted) return;
  if (++nodeCount > nodeLimit) { aborted = true; return; }
  if (togo === 0) {
    if (tw === 0 && fl === 0 && sl === SOLVED_SLICE && (depth === 0 || !IS_P2_MOVE[path[depth - 1]])) startPhase2(depth);
    return;
  }
  if (Math.max(sliceTwistPrun[tw * 495 + sl], sliceFlipPrun[fl * 495 + sl]) > togo) return;
  for (let m = 0; m < 18; m++) {
    const face = (m / 3) | 0;
    if (face === lastFace) continue;
    if (lastFace >= 0 && face === (lastFace ^ 3) && face < lastFace) continue;
    path[depth] = m;
    phase1(depth + 1, togo - 1, twistMove[tw][m], flipMove[fl][m], sliceMove[sl][m], face);
    if (aborted) return;
  }
}

// Solve one cube: the shortest two-phase answer found within the node budget,
// or no moves when none fits in 22 (an empty answer is valid, worth nothing,
// and never a crash).
function solveCube(cube) {
  startCube = cube;
  const tw0 = twistOf(cube.co);
  const fl0 = flipOf(cube.eo);
  const sl0 = sliceOf(cube.ep);
  bestPath = null;
  bestLen = 23;
  nodeCount = 0;
  aborted = false;
  nodeLimit = PER_CUBE_NODES;
  for (let d1 = 0; d1 < bestLen && !aborted; d1++) phase1(0, d1, tw0, fl0, sl0, -1);
  return bestPath ?? [];
}

const PER_CUBE_NODES = 6_000_000;

// The entry point. Read every cube in the input directory, solve each one,
// write its solution. An unreadable cube gets an empty solution, which the
// scorer counts as a valid but scoreless answer, never a crash.
const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const ids = readdirSync(INPUT_DIR).sort();
for (const id of ids) {
  const cube = cubeFromFacelets(readFileSync(join(INPUT_DIR, id, 'cube.txt'), 'utf8').trim());
  const moves = cube ? solveCube(cube) : [];
  const outDir = join(OUTPUT_DIR, id);
  mkdirSync(outDir, { recursive: true });
  writeFileSync(join(outDir, 'solution.txt'), moves.map(moveName).join(' '), 'utf8');
  console.error(`${id}: ${moves.length} moves, ${nodeCount} nodes`);
}
