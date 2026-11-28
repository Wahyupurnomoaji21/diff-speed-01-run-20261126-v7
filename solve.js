// diff-speed v7: plain JavaScript solver, exact makefun-diff 1.0.0.
//
// Used when the WebAssembly module declines a case, so it runs
// rarely; it still has to be exactly makefun-diff's answer on every
// input, including the adversarial ones the module refuses. Lines are
// interned to small integers (one integer per distinct line, the
// newline flag folded into the low bit), the greedy search runs on
// those integers with its whole V history kept, and the patch is
// rendered from the edit script. The search follows the reference
// rule exactly: common prefix, then common suffix, then the greedy
// walk with the deletion tie-break, snakes followed to the end, the
// first path to both ends wins.

const OP_KEEP = 0;
const OP_DEL = 1;
const OP_INS = 2;

// Split a text into its lines (a line keeps its "\n", except a last
// line with none) and intern each distinct line to an integer id.
// The returned ids carry the newline flag in the low bit, so two
// lines are equal exactly when their ids are equal.
function linesOf(text, table) {
  const parts = text.split('\n');
  let count = parts.length;
  if (count > 0 && parts[count - 1] === '') count--;
  const ids = new Int32Array(count);
  const hasFinalNL = text.length > 0 && text.charCodeAt(text.length - 1) === 10;
  for (let i = 0; i < count; i++) {
    let base = table.get(parts[i]);
    if (base === undefined) {
      base = table.size;
      table.set(parts[i], base);
    }
    ids[i] = (base << 1) | (i < count - 1 || hasFinalNL ? 1 : 0);
  }
  return { parts, ids, count, hasFinalNL };
}

// The greedy search on id arrays a[0..n), b[0..m). Returns the edit
// script as a Uint8Array of ops (KEEP/DEL/INS), one per line step,
// in order. The V history is kept whole (row d starts at
// d*(d+1)/2), so the backtrack can retrace the exact forward path.
function searchScript(a, b, n, m) {
  const ops = new Uint8Array(n + m);
  if (n === 0) {
    ops.fill(OP_INS, 0, m);
    return ops.subarray(0, m);
  }
  if (m === 0) {
    ops.fill(OP_DEL, 0, n);
    return ops.subarray(0, n);
  }
  const rowAt = (d) => (d * (d + 1)) >> 1;
  let V = new Int32Array(1 << 20);
  const ensure = (d) => {
    const need = rowAt(d) + d + 1;
    if (need <= V.length) return;
    let size = V.length;
    while (size < need) size *= 2;
    const bigger = new Int32Array(size);
    bigger.set(V);
    V = bigger;
  };
  // d = 0 snake.
  let x = -1;
  let y = -1;
  while (x + 1 < n && y + 1 < m && a[x + 1] === b[y + 1]) {
    x++;
    y++;
  }
  V[0] = x;
  let D = -1;
  if (x + 1 >= n && y + 1 >= m) {
    D = 0;
  } else {
    outer: for (let d = 1; ; d++) {
      ensure(d);
      const row = rowAt(d);
      const prev = rowAt(d - 1);
      for (let k = -d; k <= d; k += 2) {
        const slot = row + ((k + d) >> 1);
        let fromDel = -2;
        let fromIns = -2;
        if (k > -d) fromDel = V[prev + ((k + d - 2) >> 1)];
        if (k < d) fromIns = V[prev + ((k + d) >> 1)];
        const okDel = fromDel !== -2 && fromDel + 1 < n;
        const okIns = fromIns !== -2 && fromIns - k < m;
        if (!okDel && !okIns) {
          V[slot] = -2;
          continue;
        }
        // Deletion wins ties (the reference rule).
        if (okDel && (!okIns || fromDel + 1 >= fromIns)) {
          x = fromDel + 1;
        } else {
          x = fromIns;
        }
        y = x - k;
        while (x + 1 < n && y + 1 < m && a[x + 1] === b[y + 1]) {
          x++;
          y++;
        }
        V[slot] = x;
        if (x + 1 >= n && y + 1 >= m) {
          D = d;
          break outer;
        }
      }
    }
  }
  // Retrace the path from the end, writing ops backwards.
  let w = n + m;
  x = n - 1;
  y = m - 1;
  let d = D;
  let k = n - m;
  while (d > 0) {
    const prev = rowAt(d - 1);
    let fromDel = -2;
    let fromIns = -2;
    if (k > -d) fromDel = V[prev + ((k + d - 2) >> 1)];
    if (k < d) fromIns = V[prev + ((k + d) >> 1)];
    const okDel = fromDel !== -2 && fromDel + 1 < n;
    const okIns = fromIns !== -2 && fromIns - k < m;
    let kind;
    let xEdit;
    let yEdit;
    if (okDel && (!okIns || fromDel + 1 >= fromIns)) {
      kind = OP_DEL;
      xEdit = fromDel + 1;
      yEdit = xEdit - k;
    } else {
      kind = OP_INS;
      xEdit = fromIns;
      yEdit = xEdit - k;
    }
    // The snake between this edit and the previous one, backwards:
    // x and y move together along the diagonal, so one loop covers
    // both (x - y stays k, and xEdit - yEdit is k too).
    while (x > xEdit) {
      ops[--w] = OP_KEEP;
      x--;
      y--;
    }
    ops[--w] = kind;
    if (kind === OP_DEL) {
      x = fromDel;
      y = yEdit;
      k = k - 1;
    } else {
      x = fromIns;
      y = yEdit - 1;
      k = k + 1;
    }
    d--;
  }
  while (x >= 0) {
    ops[--w] = OP_KEEP;
    x--;
    y--;
  }
  return ops.subarray(w);
}

// One patch line: its op, the line, a newline, and "%" on a line of
// its own when the line had none.
function patchLine(out, op, pieces, i, hasFinalNL, total) {
  out.push(op, pieces[i]);
  if (i < total - 1 || hasFinalNL) out.push('\n');
  else out.push('\n%\n');
}

export function run(input) {
  const table = new Map();
  const A = linesOf(input.old, table);
  const B = linesOf(input.new, table);
  const a = A.ids;
  const b = B.ids;
  const n = A.count;
  const m = B.count;
  let prefix = 0;
  while (prefix < n && prefix < m && a[prefix] === b[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && a[n - 1 - suffix] === b[m - 1 - suffix]) suffix++;
  const mid = searchScript(
    a.subarray(prefix, n - suffix),
    b.subarray(prefix, m - suffix),
    n - prefix - suffix,
    m - prefix - suffix,
  );
  // Full op list: prefix keeps, middle script, suffix keeps.
  const ops = new Uint8Array(n + m);
  let w = 0;
  for (let i = 0; i < prefix; i++) ops[w++] = OP_KEEP;
  ops.set(mid, w);
  w += mid.length;
  for (let i = 0; i < suffix; i++) ops[w++] = OP_KEEP;
  const total = w;
  // Change runs and header counts, walking the ops once.
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (let i = 0; i < total; i++) {
    const kind = ops[i];
    if (kind === OP_KEEP) {
      o++;
      p++;
      continue;
    }
    let c = changes[changes.length - 1];
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (kind === OP_DEL) {
      c.dels++;
      o++;
      deleted++;
    } else {
      c.ins++;
      p++;
      inserted++;
    }
  }
  // Hunks: change runs at most 6 kept lines apart share one.
  const hunks = [];
  for (const c of changes) {
    const h = hunks[hunks.length - 1];
    const prev = h ? h[h.length - 1] : undefined;
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 6) h.push(c);
    else hunks.push([c]);
  }
  const out = [`makefun-diff/1 old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (const h of hunks) {
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - 3);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(3, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) patchLine(out, '=', A.parts, at, A.hasFinalNL, n);
      for (let i = 0; i < c.dels; i++) patchLine(out, '-', A.parts, c.o + i, A.hasFinalNL, n);
      for (let i = 0; i < c.ins; i++) patchLine(out, '+', B.parts, c.p + i, B.hasFinalNL, m);
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) patchLine(out, '=', A.parts, at, A.hasFinalNL, n);
  }
  return out.join('');
}
