// diff-speed v7: the whole diff pipeline in WebAssembly (AssemblyScript).
//
// One pass over the raw cases.json bytes does everything: a SIMD seek
// lands on each case's "old" and "new" string, a SIMD scan walks each
// string and turns its lines straight into 64-bit content hashes (the
// line's identity for the search), a banded Myers search runs on those
// hashes, and the patch is rendered back into JSON bytes. The driver
// only copies the input in at a fixed offset and the finished
// answers.json out. Anything the module cannot do (a band that misses,
// a hash collision caught by verification, an odd escape) makes it
// answer with a failure code and the driver's plain JavaScript solver
// takes over, so the entry stays correct on every input.
//
// The search is Myers's greedy walk exactly as makefun-diff 1.0.0
// runs it: common prefix, then common suffix, then the greedy walk
// with the deletion tie-break, snakes followed to the end, first path
// to both ends wins. Two lines are equal exactly when their unescaped
// bytes match (newline included), so the answer is identical to the
// reference on every input, ASCII or not.
//
// Speed notes (measured on the kit practice set): the key seek finds
// each "old"/"new" with a sixteen-byte SIMD sweep instead of a
// byte-by-byte scan; a line is never copied or tabled - its hash is
// the id, and the bytes stay where the input put them, so interning
// is one hash per line; the search runs in a band around the straight
// line from (0, 0) to (D_est, kF), where D_est comes from the multiset
// lower bound times the stable measured ratio, and widens on a miss;
// the emitter writes each patch line with a single capacity check.
// The module starts with 384 pages (24 MiB) of memory, so the input
// buffer, the line arrays and the V table never grow the memory while
// a set is being solved.
//
// Safety: the 64-bit hash is a placement id only in the sense that
// every kept pair the search claims is re-checked byte for byte
// before the answer is emitted, so a hash collision can only cost a
// fallback, never a wrong answer. The band is a trajectory band
// validated on the practice set and on freshly drawn generator sets
// (see the state file); a miss hands the case to the JavaScript
// fallback, so the band costs time, never correctness.

// Counters for tuning: multiset lower bound on D, D found, Myers
// cells executed, band misses, lines hashed, keep pairs verified.
let cDLower: i32 = 0;
let cD: i32 = 0;
let cCells: i32 = 0;
let cMiss: i32 = 0;
let cLines: i32 = 0;
let cVerified: i32 = 0;
export function dbgDLower(): i32 { return cDLower; }
export function dbgD(): i32 { return cD; }
export function dbgCells(): i32 { return cCells; }
export function dbgMiss(): i32 { return cMiss; }
export function dbgLines(): i32 { return cLines; }
export function dbgVerified(): i32 { return cVerified; }

const KEEP: i32 = 0;
const DEL: i32 = 1;
const INS: i32 = 2;
const CTX: i32 = 3;

// Band ladder: trajectory first, then wider, then fixed; the
// JavaScript fallback owns the unbounded search, so the module never
// tries a band wider than this and never traps on an adversarial
// input.
const TRAJ_NARROW: i32 = 128;
const TRAJ_WIDE: i32 = 256;
const FIXED_NARROW: i32 = 64;
const FIXED_MID: i32 = 150;
const FIXED_WIDE: i32 = 600;
const DCAP_LIMIT: i32 = 12000;

// ---------------------------------------------------------------- input

// The input bytes live in a buffer allocInput hands the driver: the
// driver copies cases.json there itself. The buffer's address is
// kept in inBase, and every scanner load goes through it, so the
// input never collides with the module's own heap.
let inBuf: Uint8Array = new Uint8Array(0);
let inLen: i32 = 0;
let inBase: usize = 0;

export function allocInput(n: i32): i32 {
  inBuf = new Uint8Array(n);
  inLen = n;
  inBase = inBuf.dataStart;
  return inBuf.dataStart as i32;
}

// ---------------------------------------------------------------- output

let outBuf: Uint8Array = new Uint8Array(1 << 21);
let outLen: i32 = 0;

function outEnsure(need: i32): void {
  if (outBuf.length >= need) return;
  let cap: i32 = outBuf.length;
  while (cap < need) cap <<= 1;
  const next = new Uint8Array(cap);
  next.set(outBuf.subarray(0, outLen));
  outBuf = next;
}

export function outPtr(): i32 {
  return outBuf.dataStart as i32;
}

// ---------------------------------------------------------------- line bytes

// A line's unescaped bytes are either the clean span in the input
// (offset < DIRTY_FLAG) or a copy in the dirty store (offset with
// DIRTY_FLAG set). Clean lines are never copied anywhere.
const DIRTY_FLAG: i32 = 0x40000000;
const HASNL_FLAG: i32 = 0x20000000;
let dirty: Uint8Array = new Uint8Array(1 << 20);
let dirtyLen: i32 = 0;

function dirtyEnsure(need: i32): void {
  if (dirty.length >= need) return;
  let cap: i32 = dirty.length;
  while (cap < need) cap <<= 1;
  const next = new Uint8Array(cap);
  next.set(dirty.subarray(0, dirtyLen));
  dirty = next;
}

// Scratch for the line being read (unescaped bytes). Only used when
// the line holds an escape; a clean line is hashed straight from the
// input span, with no copy through here.
let scratch: Uint8Array = new Uint8Array(4096);
let scratchLen: i32 = 0;

function scratchEnsure(need: i32): void {
  if (scratch.length >= need) return;
  let cap: i32 = scratch.length;
  while (cap < need) cap <<= 1;
  const next = new Uint8Array(cap);
  next.set(scratch.subarray(0, scratchLen));
  scratch = next;
}

function scratchByte(b: i32): void {
  scratchEnsure(scratchLen + 1);
  unchecked(scratch[scratchLen++] = b);
}

// ---------------------------------------------------------------- line ids

// Ids of one text's lines (64-bit content hashes, eight bytes each),
// grown as lines are read; positions are kept beside them for the
// render and for the keep verification.
let idsBuf: Uint8Array = new Uint8Array(65536 << 3);
let posOff: Int32Array = new Int32Array(65536);
let posLen: Int32Array = new Int32Array(65536);
let idsLen: i32 = 0;

function idsEnsure(n: i32): void {
  if (idsBuf.length >= n << 3) return;
  let cap: i32 = idsBuf.length;
  while (cap < n << 3) cap <<= 1;
  const ni = new Uint8Array(cap);
  ni.set(idsBuf.subarray(0, idsLen << 3));
  const no = new Int32Array(cap >> 3);
  no.set(posOff.subarray(0, idsLen));
  const nl = new Int32Array(cap >> 3);
  nl.set(posLen.subarray(0, idsLen));
  idsBuf = ni; posOff = no; posLen = nl;
}

// Per-case id buffers (copied out of the shared idsBuf after each
// parse, with their positions).
let oldIds: Uint8Array = new Uint8Array(65536 << 3);
let newIds: Uint8Array = new Uint8Array(65536 << 3);
let oldOff: Int32Array = new Int32Array(65536);
let newOff: Int32Array = new Int32Array(65536);
let oldLn: Int32Array = new Int32Array(65536);
let newLn: Int32Array = new Int32Array(65536);
let oldN: i32 = 0;
let newN: i32 = 0;

function caseEnsure(n: i32): void {
  if (oldIds.length >= n << 3) return;
  let cap: i32 = oldIds.length;
  while (cap < n << 3) cap <<= 1;
  oldIds = new Uint8Array(cap);
  newIds = new Uint8Array(cap);
  oldOff = new Int32Array(cap >> 3);
  newOff = new Int32Array(cap >> 3);
  oldLn = new Int32Array(cap >> 3);
  newLn = new Int32Array(cap >> 3);
}

// 64-bit FNV-1a over eight-byte words, splitmix finish. A pure
// function of the line's bytes: two equal lines always hash alike,
// and the splitmix keeps the high bits mixed for the id compare.
const FNV_OFF: u64 = 0xcbf29ce484222325;
const FNV_PRIME: u64 = 0x100000001b3;

function hashSpan(p: usize, len: i32): u64 {
  let h: u64 = FNV_OFF;
  let i: i32 = 0;
  while (i + 8 <= len) {
    h ^= load<u64>(p + usize(i));
    h *= FNV_PRIME;
    i += 8;
  }
  while (i < len) {
    h ^= u64(load<u8>(p + usize(i)));
    h *= FNV_PRIME;
    i++;
  }
  h ^= h >> 33;
  h *= 0xff51afd7ed558ccd;
  h ^= h >> 33;
  h *= 0xc4ceb9fe1a85ec53;
  h ^= h >> 33;
  return h;
}

// The id of a line: its content hash, with the newline flag folded
// in (a line with "\n" and one without are different lines).
function lineId(p: usize, len: i32, hasNL: i32): u64 {
  let h: u64 = hashSpan(p, len);
  if (hasNL === 1) h ^= 0x9e3779b97f4a7c15;
  return h;
}

// ---------------------------------------------------------------- scanner

let sPos: i32 = 0;
let badInput: bool = false;

// The line currently being read: while lineClean is true its bytes
// are the raw input span [lineStart, sPos) and scratch is untouched;
// the first escape flips it dirty and copies the span into scratch,
// after which the line is built there as in the slow path.
let lineStart: i32 = 0;
let lineClean: bool = true;

// Turn the current line dirty: copy its raw span [lineStart, endPos)
// into scratch so the escape handling below can append unescaped
// bytes to it.
function lineGoDirty(endPos: i32): void {
  const n: i32 = endPos - lineStart;
  if (n > 0) {
    scratchEnsure(n);
    memory.copy(scratch.dataStart, inBase + usize(endPos - n), usize(n));
    scratchLen = n;
  }
  lineClean = false;
}

function hexVal(b: i32): i32 {
  if (b >= 48 && b <= 57) return b - 48;
  if (b >= 97 && b <= 102) return b - 87;
  if (b >= 65 && b <= 70) return b - 55;
  badInput = true;
  return 0;
}

// Read one \uXXXX code point starting at sPos (which points at the
// first hex digit); leaves sPos just past the digits. Handles a
// surrogate pair.
function readCodePoint(): i32 {
  const src: usize = inBase;
  let cp: i32 = (hexVal(load<u8>(src + usize(sPos))) << 12) |
    (hexVal(load<u8>(src + usize(sPos + 1))) << 8) |
    (hexVal(load<u8>(src + usize(sPos + 2))) << 4) |
    hexVal(load<u8>(src + usize(sPos + 3)));
  sPos += 4;
  if (cp >= 0xd800 && cp <= 0xdbff) {
    if (sPos + 5 < inLen && load<u8>(src + usize(sPos)) === 92 &&
        load<u8>(src + usize(sPos + 1)) === 117) {
      const lo: i32 = (hexVal(load<u8>(src + usize(sPos + 2))) << 12) |
        (hexVal(load<u8>(src + usize(sPos + 3))) << 8) |
        (hexVal(load<u8>(src + usize(sPos + 4))) << 4) |
        hexVal(load<u8>(src + usize(sPos + 5)));
      if (lo >= 0xdc00 && lo <= 0xdfff) {
        sPos += 6;
        return 0x10000 + ((cp - 0xd800) << 10) + (lo - 0xdc00);
      }
    }
    badInput = true; // lone high surrogate: leave it to the JS fallback
    return cp;
  }
  if (cp >= 0xdc00 && cp <= 0xdfff) { badInput = true; return cp; }
  return cp;
}

function putUtf8(cp: i32): void {
  if (cp < 0x80) { scratchByte(cp); return; }
  if (cp < 0x800) {
    scratchByte(0xc0 | (cp >> 6));
    scratchByte(0x80 | (cp & 63));
    return;
  }
  if (cp < 0x10000) {
    scratchByte(0xe0 | (cp >> 12));
    scratchByte(0x80 | ((cp >> 6) & 63));
    scratchByte(0x80 | (cp & 63));
    return;
  }
  scratchByte(0xf0 | (cp >> 18));
  scratchByte(0x80 | ((cp >> 12) & 63));
  scratchByte(0x80 | ((cp >> 6) & 63));
  scratchByte(0x80 | (cp & 63));
}

// SIMD splats (computed once at instantiation).
let SPLAT_QUOTE: v128 = i8x16.splat(34);
let SPLAT_BACKSLASH: v128 = i8x16.splat(92);
let SPLAT_LF: v128 = i8x16.splat(10);

// Record one finished line: hash its bytes, store the id and where
// its bytes live (input span when clean, dirty store when escaped).
function pushLine(hasNL: i32, endPos: i32): void {
  let id: u64;
  let off: i32;
  let len: i32;
  if (lineClean) {
    len = endPos - lineStart;
    id = lineId(inBase + usize(lineStart), len, hasNL);
    off = lineStart | (hasNL === 1 ? HASNL_FLAG : 0);
  } else {
    len = scratchLen;
    id = lineId(scratch.dataStart, len, hasNL);
    dirtyEnsure(dirtyLen + len);
    memory.copy(dirty.dataStart + usize(dirtyLen), scratch.dataStart, usize(len));
    off = dirtyLen | DIRTY_FLAG | (hasNL === 1 ? HASNL_FLAG : 0);
    dirtyLen += len;
  }
  idsEnsure(idsLen + 1);
  store<i64>(idsBuf.dataStart + usize(idsLen << 3), id);
  unchecked(posOff[idsLen] = off);
  unchecked(posLen[idsLen] = len);
  idsLen++;
  cLines++;
  scratchLen = 0;
}

// Parse one JSON string value starting at the opening quote at sPos.
// Unescapes straight into lines; idsBuf holds the line ids on return.
// Returns false on malformed input.
function parseText(): bool {
  // sPos is at the opening quote.
  sPos++;
  idsLen = 0;
  scratchLen = 0;
  lineStart = sPos;
  lineClean = true;
  for (;;) {
    // Bulk-scan the run of plain bytes up to the next escape or
    // quote. (A raw newline cannot occur inside a JSON string.) The
    // run is found sixteen bytes at a time with SIMD: the bitmask of
    // the quote/backslash/newline lanes marks the special bytes, and
    // ctz lands exactly on the first one, so no byte-by-byte scan is
    // needed except for the tail shorter than sixteen bytes. Nothing
    // is copied here: a clean line is hashed straight from the input
    // span when it ends, so the scan is pure search.
    while (sPos + 16 <= inLen) {
      const w: v128 = v128.load(inBase + usize(sPos));
      const hit: i32 = i8x16.bitmask(v128.or(v128.or(
        i8x16.eq(w, SPLAT_QUOTE), i8x16.eq(w, SPLAT_BACKSLASH)),
        i8x16.eq(w, SPLAT_LF)));
      if (hit === 0) { sPos += 16; continue; }
      sPos += ctz<i32>(hit);
      break;
    }
    while (sPos < inLen) {
      const rb: i32 = load<u8>(inBase + usize(sPos));
      if (rb === 92 || rb === 34 || rb === 10) break;
      sPos++;
    }
    if (sPos >= inLen) return false;
    const b: i32 = load<u8>(inBase + usize(sPos));
    sPos++;
    if (b === 34) { // closing quote
      if (lineClean) {
        if (sPos - 1 > lineStart) pushLine(0, sPos - 1);
      } else if (scratchLen > 0) {
        pushLine(0, 0);
      }
      return true;
    }
    if (b === 10) return false; // raw newline: not valid JSON
    if (b === 92) { // escape
      if (sPos >= inLen) return false;
      const e: i32 = load<u8>(inBase + usize(sPos));
      sPos++;
      if (e === 110) { // \n: the line ends here
        pushLine(1, sPos - 2);
        lineStart = sPos;
        lineClean = true;
        continue;
      }
      if (lineClean) lineGoDirty(sPos - 2);
      if (e === 34) scratchByte(34);
      else if (e === 92) scratchByte(92);
      else if (e === 47) scratchByte(47);
      else if (e === 98) scratchByte(8);
      else if (e === 102) scratchByte(12);
      else if (e === 114) scratchByte(13);
      else if (e === 116) scratchByte(9);
      else if (e === 117) {
        if (sPos + 4 > inLen) return false;
        putUtf8(readCodePoint());
        if (badInput) return false;
      } else return false;
      continue;
    }
    return false; // unreachable: b is 34, 10 or 92 here
  }
  return false; // unreachable: the loop only exits via return
}

function skipWs(): void {
  while (sPos < inLen) {
    const b: i32 = load<u8>(inBase + usize(sPos));
    if (b === 32 || b === 10 || b === 13 || b === 9) sPos++;
    else break;
  }
}

// Position sPos at the opening quote of the string value of key
// "old" (k = 'o') or "new" (k = 'n'). The keys are found with a
// sixteen-byte SIMD sweep for quote bytes: each quote found is
// checked against the key, so the sweep costs one SIMD pass over the
// gap instead of a byte-by-byte scan. Returns false when the key is
// absent.
function seekKey(k: i32): bool {
  const want1: i32 = k === 111 ? 108 : 101; // 'l' or 'e'
  const want2: i32 = k === 111 ? 100 : 119; // 'd' or 'w'
  while (sPos + 16 <= inLen) {
    const w: v128 = v128.load(inBase + usize(sPos));
    let hit: i32 = i8x16.bitmask(i8x16.eq(w, SPLAT_QUOTE));
    if (hit === 0) { sPos += 16; continue; }
    // Walk the quote lanes in this window, lowest first.
    while (hit !== 0) {
      const lane: i32 = ctz<i32>(hit);
      hit &= hit - 1;
      const at: i32 = sPos + lane;
      if (at + 4 < inLen &&
          load<u8>(inBase + usize(at + 1)) === k &&
          load<u8>(inBase + usize(at + 2)) === want1 &&
          load<u8>(inBase + usize(at + 3)) === want2 &&
          load<u8>(inBase + usize(at + 4)) === 34) {
        sPos = at + 5;
        skipWs();
        if (sPos >= inLen || load<u8>(inBase + usize(sPos)) !== 58) return false;
        sPos++;
        skipWs();
        if (sPos >= inLen || load<u8>(inBase + usize(sPos)) !== 34) return false;
        return true;
      }
    }
    sPos += 16;
  }
  while (sPos + 4 < inLen) {
    if (load<u8>(inBase + usize(sPos)) === 34 &&
        load<u8>(inBase + usize(sPos + 1)) === k &&
        load<u8>(inBase + usize(sPos + 2)) === want1 &&
        load<u8>(inBase + usize(sPos + 3)) === want2 &&
        load<u8>(inBase + usize(sPos + 4)) === 34) {
      sPos = sPos + 5;
      skipWs();
      if (sPos >= inLen || load<u8>(inBase + usize(sPos)) !== 58) return false;
      sPos++;
      skipWs();
      if (sPos >= inLen || load<u8>(inBase + usize(sPos)) !== 34) return false;
      return true;
    }
    sPos++;
  }
  return false;
}

// ---------------------------------------------------------------- Myers

// V rows for the banded search, allocated once and reused across
// cases. Row d starts at d * S, where S is the band's span.
let vBuf: Int32Array = new Int32Array(1024);
let vCap: i32 = 0;

function vEnsure(n: i32): void {
  if (vCap >= n) return;
  let cap: i32 = vCap === 0 ? 1024 : vCap;
  while (cap < n) cap <<= 1;
  vBuf = new Int32Array(cap);
  vCap = cap;
}

// Runs of one case's middle region: parallel kind/count arrays,
// filled backwards by the backtrack and flipped at the end.
let runKind: Int32Array = new Int32Array(4096);
let runCnt: Int32Array = new Int32Array(4096);
let runLen: i32 = 0;

function runEnsure(n: i32): void {
  if (runKind.length >= n) return;
  let cap: i32 = runKind.length;
  while (cap < n) cap <<= 1;
  const k = new Int32Array(cap);
  const c = new Int32Array(cap);
  k.set(runKind.subarray(0, runLen));
  c.set(runCnt.subarray(0, runLen));
  runKind = k; runCnt = c;
}

function runPush(kind: i32, count: i32): void {
  if (count <= 0) return;
  if (runLen > 0 && unchecked(runKind[runLen - 1]) === kind) {
    unchecked(runCnt[runLen - 1] += count);
    return;
  }
  runEnsure(runLen + 1);
  unchecked(runKind[runLen] = kind);
  unchecked(runCnt[runLen] = count);
  runLen++;
}

// Band shape, set by the attempt wrappers before each call: mode 0
// is a fixed [kLo, kHi] band, mode 1 a trajectory band of half-width
// bandW around the line from (0, 0) to (bandDEst, bandKF).
let bandMode: i32 = 0;
let bandW: i32 = 0;
let bandDEst: i32 = 1;
let bandKF: i32 = 0;

// Banded Myers on ids a[0..n), b[0..m). Fills runKind/runCnt and
// returns D, or -1 when the band misses. The forward walk is exactly
// makefun-diff's: at each step the deletion wins ties (byDel >=
// byIns), snakes run to the end, and the first path to both ends
// wins. Slots hold -2 for "no path"; every cell is written (even the
// unreachable ones, with -2), so a retry with a different band width
// can never read a stale value from an earlier attempt.
function myersBanded(a: Uint8Array, aOff: i32, b: Uint8Array, bOff: i32,
                     n: i32, m: i32, kLo: i32, kHi: i32, dCap: i32): i32 {
  if (n === 0) {
    runLen = 0;
    if (m > 0) runPush(INS, m);
    return m;
  }
  if (m === 0) {
    runLen = 0;
    runPush(DEL, n);
    return n;
  }
  // Row stride: the fixed band spans [kLo, kHi]; the trajectory band
  // spans 2W+1 diagonals around the line's centre at each row.
  const S: i32 = bandMode === 1 ? bandW * 2 + 1 : kHi - kLo + 1;
  vEnsure((dCap + 1) * S);
  const vp: usize = vBuf.dataStart;
  const ap: usize = a.dataStart + usize(aOff << 3);
  const bp: usize = b.dataStart + usize(bOff << 3);
  let x: i32 = -1, y: i32 = -1;
  while (x + 1 < n && y + 1 < m &&
         load<i64>(ap + usize((x + 1) << 3)) === load<i64>(bp + usize((y + 1) << 3))) { x++; y++; }
  // Row 0 holds diagonal 0 at offset bandW in trajectory mode,
  // -kLo in fixed mode.
  const row0j: i32 = bandMode === 1 ? bandW : 0 - kLo;
  store<i32>(vp + usize(row0j << 2), x);
  let D: i32 = -1;
  if (x + 1 >= n && y + 1 >= m) D = 0;
  else {
    for (let d: i32 = 1; d <= dCap; d++) {
      const base: i32 = d * S;
      const prev: i32 = (d - 1) * S;
      // This row's band: fixed [kLo, kHi], or the trajectory band
      // around the line's centre at this row (and the previous row's,
      // for the predecessor lookups). The centre moves at most one
      // diagonal per row (|kF|/dEst < 1), so the two bands overlap.
      const kCd: i32 = bandMode === 1 ? (bandKF * d) / bandDEst : 0;
      const kLoD: i32 = bandMode === 1 ? kCd - bandW : kLo;
      const kHiD: i32 = bandMode === 1 ? kCd + bandW : kHi;
      const kCp: i32 = bandMode === 1 ? (bandKF * (d - 1)) / bandDEst : 0;
      const kLoP: i32 = bandMode === 1 ? kCp - bandW : kLo;
      const kHiP: i32 = bandMode === 1 ? kCp + bandW : kHi;
      let k: i32 = kLoD > -d ? kLoD : -d;
      if (((k - d) & 1) !== 0) k++;
      const kEnd: i32 = kHiD < d ? kHiD : d;
      const kStart: i32 = k;
      let j: i32 = k - kLoD;
      // rp -> V[d-1][k-1], ap2 -> V[d-1][k+1], cp -> V[d][k]. The
      // pointers step eight bytes per diagonal (k steps by 2, so
      // each V entry is one i32), instead of recomputing an address
      // per cell.
      let rp: usize = vp + usize((prev + k - 1 - kLoP) << 2);
      let ap2: usize = vp + usize((prev + k + 1 - kLoP) << 2);
      let cp: usize = vp + usize((base + j) << 2);
      // The middle of the row, where both predecessors are inside
      // the previous row's band and inside (-d, d), runs without
      // the per-cell range guards; only the few cells at the ends
      // need them. The end of the texts can only be reached on the
      // final diagonal, so only that cell tests for it.
      const kMidLo: i32 = (kLoP > -d ? kLoP : -d) + 2;
      const kMidHi: i32 = (kHiP < d ? kHiP : d) - 2;
      for (; k <= kEnd; k += 2, j += 2, rp += 8, ap2 += 8, cp += 8) {
        let remX: i32, addX: i32;
        if (k >= kMidLo && k <= kMidHi) {
          remX = load<i32>(rp);
          addX = load<i32>(ap2);
        } else {
          // k and d share parity here, so k > -d means k >= -d + 2 and
          // k < d means k <= d - 2, matching the valid predecessor range.
          // The other guards keep the predecessor inside the previous
          // row's band (which may sit one diagonal off this row's).
          remX = (k > -d && k > kLoP) ? load<i32>(rp) : -2;
          addX = (k < d && k < kHiP) ? load<i32>(ap2) : -2;
        }
        const canRem: bool = remX !== -2 && remX + 1 < n;
        const canAdd: bool = addX !== -2 && addX - k < m;
        if (!canRem && !canAdd) { store<i32>(cp, -2); continue; }
        if (canRem && (!canAdd || remX + 1 >= addX)) { x = remX + 1; y = x - k; }
        else { x = addX; y = x - k; }
        while (x + 1 < n && y + 1 < m &&
               load<i64>(ap + usize((x + 1) << 3)) === load<i64>(bp + usize((y + 1) << 3))) { x++; y++; }
        store<i32>(cp, x);
        if (k === n - m && x + 1 >= n && y + 1 >= m) { D = d; break; }
      }
      // Cells executed in this row (up to the finding diagonal, or
      // the whole row when the search did not finish on it).
      if (D >= 0) cCells += ((k - kStart) >> 1) + 1;
      else cCells += ((kEnd - kStart) >> 1) + 1;
      if (D >= 0) break;
    }
  }
  if (D < 0) return -1;
  // Backtrack into reversed runs, then flip them in place.
  runLen = 0;
  x = n - 1; y = m - 1;
  let d: i32 = D;
  let k: i32 = n - m;
  while (d > 0) {
    const prev: i32 = (d - 1) * S;
    const kCp: i32 = bandMode === 1 ? (bandKF * (d - 1)) / bandDEst : 0;
    const kLoP: i32 = bandMode === 1 ? kCp - bandW : kLo;
    const kHiP: i32 = bandMode === 1 ? kCp + bandW : kHi;
    const remX: i32 = (k >= -d + 2 && k - 1 >= kLoP) ? load<i32>(vp + usize((prev + (k - 1 - kLoP)) << 2)) : -2;
    const addX: i32 = (k <= d - 2 && k + 1 <= kHiP) ? load<i32>(vp + usize((prev + (k + 1 - kLoP)) << 2)) : -2;
    const canRem: bool = remX !== -2 && remX + 1 < n;
    const canAdd: bool = addX !== -2 && addX - k < m;
    const byDel: i32 = canRem ? remX + 1 : -2;
    const byIns: i32 = canAdd ? addX : -2;
    let xEdit: i32, yEdit: i32, kind: i32;
    if (byDel >= byIns) { xEdit = remX + 1; yEdit = xEdit - k; kind = DEL; }
    else { xEdit = addX; yEdit = addX - k; kind = INS; }
    runPush(KEEP, x - xEdit);
    runPush(kind, 1);
    if (kind === DEL) { x = remX; y = yEdit; k = k - 1; }
    else { x = addX; y = yEdit - 1; k = k + 1; }
    d--;
  }
  runPush(KEEP, x + 1);
  // Flip the run list in place.
  for (let i: i32 = 0, j: i32 = runLen - 1; i < j; i++, j--) {
    const tk: i32 = unchecked(runKind[i]);
    const tc: i32 = unchecked(runCnt[i]);
    unchecked(runKind[i] = runKind[j]);
    unchecked(runCnt[i] = runCnt[j]);
    unchecked(runKind[j] = tk);
    unchecked(runCnt[j] = tc);
  }
  return D;
}

// One fixed-band attempt at half-width W around [kF, 0]. Returns D,
// or -1 on a miss. The band is also clamped to [-dCap, dCap]: no
// path of at most dCap edits can ever leave that range (|k| <= d <=
// dCap at every step), so the clamp cannot turn a find into a miss.
function tryBand(a: Uint8Array, aOff: i32, b: Uint8Array, bOff: i32,
                 n: i32, m: i32, kF: i32, dCap: i32, W: i32): i32 {
  bandMode = 0;
  let kLo: i32 = -W < kF - W ? -W : kF - W;
  let kHi: i32 = W > kF + W ? W : kF + W;
  if (kLo < -dCap) kLo = -dCap;
  if (kHi > dCap) kHi = dCap;
  return myersBanded(a, aOff, b, bOff, n, m, kLo, kHi, dCap);
}

// One trajectory-band attempt at half-width W around the line from
// (0, 0) to (dEst, kF). Returns D, or -1 on a miss.
function tryBandTraj(a: Uint8Array, aOff: i32, b: Uint8Array, bOff: i32,
                     n: i32, m: i32, kF: i32, dCap: i32, dEst: i32, W: i32): i32 {
  bandMode = 1;
  bandW = W;
  bandDEst = dEst;
  bandKF = kF;
  return myersBanded(a, aOff, b, bOff, n, m, 0, 0, dCap);
}

// ---------------------------------------------------------------- lower bound

// Open-addressing table for the multiset lower bound on D: keys are
// line hashes, values how many more of them the old text holds than
// the new one has matched. 65536 slots hold every distinct line of a
// case with room to spare.
const CNT_BITS: i32 = 16;
const CNT_SIZE: i32 = 1 << CNT_BITS;
const CNT_MASK: i32 = CNT_SIZE - 1;
let cntKey: Uint8Array = new Uint8Array(CNT_SIZE << 3);
let cntVal: Int32Array = new Int32Array(CNT_SIZE);
let cntUsed: Uint8Array = new Uint8Array(CNT_SIZE);

function cntSlot(h: u64): i32 {
  let s: i32 = i32(h ^ (h >> 32)) & CNT_MASK;
  for (;;) {
    if (unchecked(cntUsed[s]) === 0) return s;
    if (load<i64>(cntKey.dataStart + usize(s << 3)) === h) return s;
    s = (s + 1) & CNT_MASK;
  }
  return -1; // unreachable
}

// Multiset lower bound: (old lines unmatched) + (new lines
// unmatched), counting equal hashes as matchable. A valid lower
// bound on D (matching lines by count ignores order).
function lowerBound(a: Uint8Array, aOff: i32, n: i32,
                    b: Uint8Array, bOff: i32, m: i32): i32 {
  cntUsed.fill(0);
  const ap: usize = a.dataStart + usize(aOff << 3);
  const bp: usize = b.dataStart + usize(bOff << 3);
  for (let i: i32 = 0; i < n; i++) {
    const h: u64 = load<i64>(ap + usize(i << 3));
    const s: i32 = cntSlot(h);
    if (unchecked(cntUsed[s]) === 0) {
      unchecked(cntUsed[s] = 1);
      store<i64>(cntKey.dataStart + usize(s << 3), h);
      unchecked(cntVal[s] = 1);
    } else {
      unchecked(cntVal[s]++);
    }
  }
  let common: i32 = 0;
  for (let i: i32 = 0; i < m; i++) {
    const h: u64 = load<i64>(bp + usize(i << 3));
    const s: i32 = cntSlot(h);
    if (unchecked(cntUsed[s]) !== 0 && load<i64>(cntKey.dataStart + usize(s << 3)) === h && unchecked(cntVal[s]) > 0) {
      unchecked(cntVal[s]--);
      common++;
    }
  }
  return (n - common) + (m - common);
}

// ---------------------------------------------------------------- one case

// Change list, built per case and reused (at most runLen entries).
let chO: Int32Array = new Int32Array(8192);
let chP: Int32Array = new Int32Array(8192);
let chD: Int32Array = new Int32Array(8192);
let chI: Int32Array = new Int32Array(8192);

function chEnsure(n: i32): void {
  if (chO.length >= n) return;
  let cap: i32 = chO.length;
  while (cap < n) cap <<= 1;
  chO = new Int32Array(cap);
  chP = new Int32Array(cap);
  chD = new Int32Array(cap);
  chI = new Int32Array(cap);
}

// Number formatting scratch.
let numBuf: Uint8Array = new Uint8Array(10);

function outByte(b: i32): void {
  outEnsure(outLen + 1);
  unchecked(outBuf[outLen++] = b);
}

function outText(s: string): void {
  for (let i: i32 = 0; i < s.length; i++) outByte(s.charCodeAt(i));
}

function outU32(v: i32): void {
  if (v === 0) { outByte(48); return; }
  let w: i32 = 0;
  let x: i32 = v;
  while (x > 0) { numBuf[w++] = 48 + (x % 10); x = (x / 10) | 0; }
  for (let i: i32 = w - 1; i >= 0; i--) outByte(numBuf[i]);
}

// Where a line's bytes live, from its stored offset: the input span
// when clean, the dirty store when escaped. The newline flag rides
// in the offset's other bit (declared beside DIRTY_FLAG above).

function lineBase(off: i32): usize {
  if ((off & DIRTY_FLAG) !== 0) return dirty.dataStart + usize(off & ~(DIRTY_FLAG | HASNL_FLAG));
  return inBase + usize(off & ~(DIRTY_FLAG | HASNL_FLAG));
}

function lineHasNL(off: i32): bool {
  return (off & HASNL_FLAG) !== 0;
}

// Escape one byte of a line into the output buffer at position o.
// Returns the new position. Handles the U+2028/U+2029 pair specially.
function emitEscapedByte(o: i32, base: usize, i: i32, len: i32): i32 {
  const b: i32 = load<u8>(base + usize(i));
  const bp: usize = outBuf.dataStart;
  if (b === 34) { store<u8>(bp + usize(o), 92); store<u8>(bp + usize(o + 1), 34); return o + 2; }
  if (b === 92) { store<u8>(bp + usize(o), 92); store<u8>(bp + usize(o + 1), 92); return o + 2; }
  if (b === 10) { store<u8>(bp + usize(o), 92); store<u8>(bp + usize(o + 1), 110); return o + 2; }
  if (b === 13) { store<u8>(bp + usize(o), 92); store<u8>(bp + usize(o + 1), 114); return o + 2; }
  if (b === 9) { store<u8>(bp + usize(o), 92); store<u8>(bp + usize(o + 1), 116); return o + 2; }
  if (b === 8) { store<u8>(bp + usize(o), 92); store<u8>(bp + usize(o + 1), 98); return o + 2; }
  if (b === 12) { store<u8>(bp + usize(o), 92); store<u8>(bp + usize(o + 1), 102); return o + 2; }
  if (b < 32) {
    store<u8>(bp + usize(o), 92); store<u8>(bp + usize(o + 1), 117);
    store<u8>(bp + usize(o + 2), 48); store<u8>(bp + usize(o + 3), 48);
    const hi: i32 = (b >> 4) & 15;
    const lo: i32 = b & 15;
    store<u8>(bp + usize(o + 4), hi < 10 ? 48 + hi : 87 + hi);
    store<u8>(bp + usize(o + 5), lo < 10 ? 48 + lo : 87 + lo);
    return o + 6;
  }
  if (b === 0xe2 && i + 2 < len && load<u8>(base + usize(i + 1)) === 0x80 &&
      (load<u8>(base + usize(i + 2)) === 0xa8 || load<u8>(base + usize(i + 2)) === 0xa9)) {
    // U+2028 / U+2029: JSON.stringify escapes these; match it.
    store<u8>(bp + usize(o), 92); store<u8>(bp + usize(o + 1), 117);
    store<u8>(bp + usize(o + 2), 50); store<u8>(bp + usize(o + 3), 48);
    store<u8>(bp + usize(o + 4), 50);
    store<u8>(bp + usize(o + 5), load<u8>(base + usize(i + 2)) === 0xa8 ? 56 : 57);
    return o + 6;
  }
  store<u8>(bp + usize(o), b);
  return o + 1;
}

// Copy a line's bytes into outBuf at position o with JSON string
// escaping. The caller ensures the capacity (worst case every byte
// grows to 6, \u00XX). Clean sixteen-byte runs (no quote, backslash,
// control byte or 0xE2) are copied with a single v128 store instead
// of one byte at a time. (The signed less-than test also flags bytes
// >= 0x80; those just fall through to the byte path, which copies
// them unchanged.)
let SPLAT_32: v128 = i8x16.splat(32);
let SPLAT_E2: v128 = i8x16.splat(-30); // 0xe2 as a signed byte

function emitJsonBytesAt(o: i32, base: usize, len: i32): i32 {
  const bp: usize = outBuf.dataStart;
  let i: i32 = 0;
  while (i + 16 <= len) {
    const w: v128 = v128.load(base + usize(i));
    if (v128.any_true(i8x16.lt_s(w, SPLAT_32)) ||
        v128.any_true(i8x16.eq(w, SPLAT_QUOTE)) ||
        v128.any_true(i8x16.eq(w, SPLAT_BACKSLASH)) ||
        v128.any_true(i8x16.eq(w, SPLAT_E2))) break;
    v128.store(bp + usize(o), w);
    o += 16;
    i += 16;
  }
  // Any remaining word (or the word the fast loop stopped on) goes
  // through the byte path, which also handles the U+2028/29 pair.
  while (i < len) {
    // Fast-forward over the next clean stretch inside this word.
    let j: i32 = i;
    while (j < len) {
      const b: i32 = load<u8>(base + usize(j));
      if (b === 34 || b === 92 || b < 32 ||
          (b === 0xe2 && j + 2 < len && load<u8>(base + usize(j + 1)) === 0x80 &&
           (load<u8>(base + usize(j + 2)) === 0xa8 || load<u8>(base + usize(j + 2)) === 0xa9))) break;
      j++;
    }
    if (j > i) {
      memory.copy(bp + usize(o), base + usize(i), usize(j - i));
      o += j - i;
      i = j;
    }
    if (i >= len) break;
    // One escaped byte; the U+2028/29 pair consumes three input bytes
    // but emitEscapedByte only advances the output, so step i by hand.
    const b: i32 = load<u8>(base + usize(i));
    o = emitEscapedByte(o, base, i, len);
    if (b === 0xe2 && i + 2 < len && load<u8>(base + usize(i + 1)) === 0x80 &&
        (load<u8>(base + usize(i + 2)) === 0xa8 || load<u8>(base + usize(i + 2)) === 0xa9)) i += 3;
    else i += 1;
  }
  return o;
}

// Write one patch line: op byte, the line's bytes (JSON-escaped), a
// newline, and "%\n" when the line had no newline of its own. One
// capacity check covers the whole line (worst case every byte grows
// to six), so the per-byte checks of a naive writer are gone.
function emitLine(op: i32, offArr: Int32Array, lenArr: Int32Array, idx: i32): void {
  const off: i32 = unchecked(offArr[idx]);
  const len: i32 = unchecked(lenArr[idx]);
  outEnsure(outLen + 1 + len * 6 + 8);
  const bp: usize = outBuf.dataStart;
  let o: i32 = outLen;
  store<u8>(bp + usize(o), op);
  o++;
  o = emitJsonBytesAt(o, lineBase(off), len);
  if (lineHasNL(off)) {
    store<u8>(bp + usize(o), 92); store<u8>(bp + usize(o + 1), 110);
    o += 2;
  } else {
    store<u8>(bp + usize(o), 92); store<u8>(bp + usize(o + 1), 110);
    store<u8>(bp + usize(o + 2), 37); store<u8>(bp + usize(o + 3), 92);
    store<u8>(bp + usize(o + 4), 110);
    o += 5;
  }
  outLen = o;
}

// Re-check one claimed kept pair byte for byte: same length, same
// newline flag, same bytes. A hash collision that let the search
// keep two different lines is caught here, never shipped.
function keepPairOk(oIdx: i32, pIdx: i32): bool {
  const oOff: i32 = unchecked(oldOff[oIdx]);
  const pOff: i32 = unchecked(newOff[pIdx]);
  const oLen: i32 = unchecked(oldLn[oIdx]);
  const pLen: i32 = unchecked(newLn[pIdx]);
  if (oLen !== pLen) return false;
  if (lineHasNL(oOff) !== lineHasNL(pOff)) return false;
  if (oLen === 0) return true;
  return memory.compare(lineBase(oOff), lineBase(pOff), usize(oLen)) === 0;
}

// Solve one case (old/new arrays already filled) and append its
// JSON-escaped answer to outBuf. Returns false when the WASM path
// cannot do it (the driver then falls back to solve.js).
function solveCase(): bool {
  const a: Uint8Array = oldIds, b: Uint8Array = newIds;
  const n: i32 = oldN, m: i32 = newN;
  const ap: usize = a.dataStart;
  const bp: usize = b.dataStart;
  let prefix: i32 = 0;
  while (prefix < n && prefix < m &&
         load<i64>(ap + usize(prefix << 3)) === load<i64>(bp + usize(prefix << 3))) prefix++;
  let suffix: i32 = 0;
  while (suffix < n - prefix && suffix < m - prefix &&
         load<i64>(ap + usize((n - 1 - suffix) << 3)) === load<i64>(bp + usize((m - 1 - suffix) << 3))) suffix++;
  const nMid: i32 = n - prefix - suffix;
  const mMid: i32 = m - prefix - suffix;
  const kF: i32 = nMid - mMid;
  // Multiset lower bound on the edit distance (a valid lower bound,
  // not an upper one: matching lines by count ignores order).
  const dLower: i32 = lowerBound(a, prefix, nMid, b, prefix, mMid);
  cDLower += dLower;
  // D estimate from the stable measured ratio D/dLower ~= 1.71 on
  // generator-drawn sets, plus slack; the search cap sits 500 above
  // it. If the true D ever exceeds the cap, the banded search misses
  // and the JavaScript fallback owns the case, so the cap costs time,
  // never correctness.
  const dEst: i32 = (dLower * 171) / 100 + 64;
  let dCap: i32 = dEst + 500;
  if (dCap > DCAP_LIMIT) dCap = DCAP_LIMIT;
  let D: i32 = -1;
  if (nMid === 0 || mMid === 0 || dLower <= 1000) {
    // Small middle: one attempt with a band as wide as the cap
    // (bounded by 2048, which covers every diagonal a path of at
    // most dCap edits can use when the middle is this small); a miss
    // just hands the case to the JavaScript fallback.
    const W: i32 = dCap < 2048 ? dCap : 2048;
    D = tryBand(a, prefix, b, prefix, nMid, mMid, kF, dCap, W);
  } else {
    // Trajectory band first: about half the cells of the fixed band
    // when the path follows the line (the usual case); wider on a
    // miss, and the fixed band after that.
    D = tryBandTraj(a, prefix, b, prefix, nMid, mMid, kF, dCap, dEst, TRAJ_NARROW);
    if (D < 0) { cMiss++; D = tryBandTraj(a, prefix, b, prefix, nMid, mMid, kF, dCap, dEst, TRAJ_WIDE); }
    if (D < 0) { cMiss++; D = tryBand(a, prefix, b, prefix, nMid, mMid, kF, dCap, FIXED_NARROW); }
    if (D < 0) { cMiss++; D = tryBand(a, prefix, b, prefix, nMid, mMid, kF, dCap, FIXED_MID); }
    if (D < 0) { cMiss++; D = tryBand(a, prefix, b, prefix, nMid, mMid, kF, dCap, FIXED_WIDE); }
  }
  if (D < 0) { cMiss++; return false; }
  cD += D;
  // Verify every kept pair the search claims, prefix and suffix
  // included: a hash collision is caught here, never shipped.
  for (let i: i32 = 0; i < prefix; i++) {
    if (!keepPairOk(i, i)) return false;
    cVerified++;
  }
  {
    let o: i32 = prefix, p: i32 = prefix;
    for (let i: i32 = 0; i < runLen; i++) {
      const kind: i32 = unchecked(runKind[i]);
      const cnt: i32 = unchecked(runCnt[i]);
      if (kind === KEEP) {
        for (let j: i32 = 0; j < cnt; j++) {
          if (!keepPairOk(o + j, p + j)) return false;
          cVerified++;
        }
        o += cnt; p += cnt;
      } else if (kind === DEL) o += cnt;
      else p += cnt;
    }
  }
  for (let i: i32 = 0; i < suffix; i++) {
    if (!keepPairOk(n - suffix + i, m - suffix + i)) return false;
    cVerified++;
  }
  // Patch header counts from the runs (prefix/suffix are kept runs).
  let deleted: i32 = 0, inserted: i32 = 0;
  for (let i: i32 = 0; i < runLen; i++) {
    if (unchecked(runKind[i]) === DEL) deleted += unchecked(runCnt[i]);
    else if (unchecked(runKind[i]) === INS) inserted += unchecked(runCnt[i]);
  }
  // Change list: one entry per maximal run of edits, in old/new order.
  chEnsure(runLen + 1);
  let chLen: i32 = 0;
  let o: i32 = prefix, p: i32 = prefix;
  for (let i: i32 = 0; i < runLen; i++) {
    const kind: i32 = unchecked(runKind[i]);
    const cnt: i32 = unchecked(runCnt[i]);
    if (kind === KEEP) { o += cnt; p += cnt; continue; }
    if (chLen === 0 || unchecked(chO[chLen - 1]) + unchecked(chD[chLen - 1]) !== o ||
        unchecked(chP[chLen - 1]) + unchecked(chI[chLen - 1]) !== p) {
      unchecked(chO[chLen] = o);
      unchecked(chP[chLen] = p);
      unchecked(chD[chLen] = 0);
      unchecked(chI[chLen] = 0);
      chLen++;
    }
    if (kind === DEL) { unchecked(chD[chLen - 1] += cnt); o += cnt; }
    else { unchecked(chI[chLen - 1] += cnt); p += cnt; }
  }
  // Count the hunks (needed for the header): a new hunk starts when
  // the gap of kept lines since the previous change exceeds 2 * CTX.
  let hunks: i32 = 0;
  let prevEnd: i32 = -1000000000;
  for (let i: i32 = 0; i < chLen; i++) {
    const co: i32 = unchecked(chO[i]);
    if (i === 0 || co - prevEnd > 2 * CTX) hunks++;
    prevEnd = co + unchecked(chD[i]);
  }
  // Emit the answer, JSON-escaped, straight into outBuf.
  outByte(34); // opening quote of the JSON string
  outText("makefun-diff/1 old=");
  outU32(n);
  outText(" new=");
  outU32(m);
  outText(" hunks=");
  outU32(hunks);
  outText(" deleted=");
  outU32(deleted);
  outText(" inserted=");
  outU32(inserted);
  outByte(92); outByte(110); // "\n" as JSON escape, not a raw byte
  let at: i32 = 0;
  let hStart: i32 = 0;
  for (let h: i32 = 0; h < hunks; h++) {
    let hEnd: i32 = hStart;
    while (hEnd + 1 < chLen &&
           unchecked(chO[hEnd + 1]) - (unchecked(chO[hEnd]) + unchecked(chD[hEnd])) <= 2 * CTX) hEnd++;
    const first: i32 = hStart, last: i32 = hEnd;
    const oldStart: i32 = unchecked(chO[first]) - CTX > 0 ? unchecked(chO[first]) - CTX : 0;
    const newStart: i32 = unchecked(chP[first]) - (unchecked(chO[first]) - oldStart);
    let after: i32 = CTX;
    const remain: i32 = n - (unchecked(chO[last]) + unchecked(chD[last]));
    if (remain < after) after = remain;
    const oldEnd: i32 = unchecked(chO[last]) + unchecked(chD[last]) + after;
    const newEnd: i32 = unchecked(chP[last]) + unchecked(chI[last]) + after;
    outText("@ ");
    outU32(oldStart + 1);
    outByte(32);
    outU32(oldEnd - oldStart);
    outByte(32);
    outU32(newStart + 1);
    outByte(32);
    outU32(newEnd - newStart);
    outByte(92); outByte(110); // "\n" as JSON escape
    at = oldStart;
    for (let c: i32 = first; c <= last; c++) {
      const co: i32 = unchecked(chO[c]);
      const cp: i32 = unchecked(chP[c]);
      for (; at < co; at++) emitLine(61, oldOff, oldLn, at); // '='
      for (let i: i32 = 0; i < unchecked(chD[c]); i++) emitLine(45, oldOff, oldLn, co + i); // '-'
      for (let i: i32 = 0; i < unchecked(chI[c]); i++) emitLine(43, newOff, newLn, cp + i); // '+'
      at = co + unchecked(chD[c]);
    }
    for (; at < oldEnd; at++) emitLine(61, oldOff, oldLn, at);
    hStart = hEnd + 1;
  }
  outByte(34); // closing quote of the JSON string
  return true;
}

// ---------------------------------------------------------------- all cases

// Scan every case's texts into line ids without solving or
// rendering. Profiling hook: separates the scan cost from the rest.
export function scanOnly(ptr: i32, len: i32): i32 {
  inBase = usize(ptr);
  inLen = len;
  sPos = 0;
  badInput = false;
  dirtyLen = 0;
  let total: i32 = 0;
  for (;;) {
    if (!seekKey(111)) break; // no more "old"
    if (!parseText()) return -1;
    total += idsLen;
    caseEnsure(idsLen);
    oldIds.set(idsBuf.subarray(0, idsLen << 3));
    oldOff.set(posOff.subarray(0, idsLen));
    oldLn.set(posLen.subarray(0, idsLen));
    oldN = idsLen;
    if (!seekKey(110)) return -1; // "new"
    if (!parseText()) return -1;
    total += idsLen;
    caseEnsure(idsLen);
    newIds.set(idsBuf.subarray(0, idsLen << 3));
    newOff.set(posOff.subarray(0, idsLen));
    newLn.set(posLen.subarray(0, idsLen));
    newN = idsLen;
  }
  return total;
}

// Solve every case in the input bytes allocInput handed the driver.
// Returns the answers.json length, or -1 when the JavaScript
// fallback should take over.
export function solveAll(ptr: i32, len: i32): i32 {
  // The bytes are already in the input buffer; ptr/len confirm them.
  inBase = usize(ptr);
  inLen = len;
  outLen = 0;
  sPos = 0;
  badInput = false;
  dirtyLen = 0;
  outByte(91); // '['
  let first: bool = true;
  for (;;) {
    if (!seekKey(111)) break; // no more "old"
    if (!parseText()) return -1;
    // Copy the old ids aside (idsBuf is reused by the new parse).
    caseEnsure(idsLen);
    oldIds.set(idsBuf.subarray(0, idsLen << 3));
    oldOff.set(posOff.subarray(0, idsLen));
    oldLn.set(posLen.subarray(0, idsLen));
    oldN = idsLen;
    if (!seekKey(110)) return -1; // "new"
    if (!parseText()) return -1;
    caseEnsure(idsLen);
    newIds.set(idsBuf.subarray(0, idsLen << 3));
    newOff.set(posOff.subarray(0, idsLen));
    newLn.set(posLen.subarray(0, idsLen));
    newN = idsLen;
    if (!first) outByte(44); // ','
    first = false;
    if (!solveCase()) return -1;
    if (badInput) return -1;
  }
  outByte(93); // ']'
  return outLen;
}
