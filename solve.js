// Fast drop-in for makefun-diff 1.0.0, written from scratch for diff-speed-01-run-20261126.
// Returns exactly makefun-diff 1.0.0's patch for every input, faster:
//  - lines are interned to small integer ids (Map<string, number>), so every line
//    comparison in a snake is one integer compare, with exact (not hashed) equality;
//  - Myers's greedy search keeps only the furthest x per diagonal in Int32Array
//    history (no path objects, no linked lists), and the edit script is rebuilt
//    by backtracking with the same tie-break the reference uses: the candidate
//    further into the old text wins, and the deletion wins when both reach one point.
//  - the patch is then built by the same grouping/hunk rule as the reference.

const KEEP = '=';
const DELETE = '-';
const INSERT = '+';
const FORMAT = 'makefun-diff/1';
const CONTEXT = 3;

/** A text's lines, each with its "\n" (the last one without, when the text does not end in one). */
function tokenize(text) {
  const parts = text.split('\n');
  const lines = [];
  const last = parts.length - 1;
  for (let i = 0; i < last; i++) lines.push(parts[i] + '\n');
  if (parts[last] !== '') lines.push(parts[last]);
  return lines;
}

/**
 * The runs of the edit script of id arrays a into b: [{ kind, count }], in order.
 * Same script the reference's editRuns finds: same d/k iteration order, same
 * first-to-reach-both-ends exit, same deletion-on-tie rule, same edge guards.
 */
function editRuns(a, b) {
  const N = a.length;
  const M = b.length;
  if (N === 0 && M === 0) return [];
  // Vs[d] is an Int32Array of length 2d+1, index k+d, holding the x (old lines
  // consumed) the furthest path of d edits reaches on diagonal k after its snake,
  // stored as x+1 so 0 means no path exists on that diagonal (no fill needed).
  const Vs = [];
  let x = 0;
  let y = 0;
  while (x < N && y < M && a[x] === b[y]) { x++; y++; }
  const v0 = new Int32Array(1);
  v0[0] = x + 1;
  Vs.push(v0);
  if (x === N && y === M) return x > 0 ? [{ kind: KEEP, count: x }] : [];
  let fd = -1;
  let fk = 0;
  outer:
  for (let d = 1; d <= N + M; d++) {
    const vd = new Int32Array(2 * d + 1);
    const prev = Vs[d - 1];
    for (let k = -d; k <= d; k += 2) {
      // V_{d-1}[k-1] (deletion's source) and V_{d-1}[k+1] (insertion's source).
      const delRaw = (k > -d ? prev[k + d - 2] : 0) - 1;
      const insRaw = (k < d ? prev[k + d] : 0) - 1;
      // Guards, same as the reference: a deletion needs an old line left, an
      // insertion needs a new line left.
      const delValid = delRaw >= 0 && delRaw < N;
      const insValid = insRaw >= 0 && insRaw - (k + 1) < M;
      if (!delValid && !insValid) continue;
      // Further into the old text wins; deletion wins the tie.
      let xx = delValid && (!insValid || delRaw + 1 >= insRaw) ? delRaw + 1 : insRaw;
      let yy = xx - k;
      while (xx < N && yy < M && a[xx] === b[yy]) { xx++; yy++; }
      vd[k + d] = xx + 1;
      if (xx === N && yy === M) { Vs[d] = vd; fd = d; fk = k; break outer; }
    }
    Vs.push(vd);
  }
  if (fd < 0) throw new Error('makefun-diff: the search ended without reaching both ends');
  // Backtrack the script from (fd, fk), unwinding each snake, then the edit.
  const ops = [];
  let cd = fd;
  let ck = fk;
  let cx = Vs[fd][fk + fd] - 1;
  while (cd > 0) {
    const prev = Vs[cd - 1];
    const delRaw = (ck > -cd ? prev[ck + cd - 2] : 0) - 1;
    const insRaw = (ck < cd ? prev[ck + cd] : 0) - 1;
    const delValid = delRaw >= 0 && delRaw < N;
    const insValid = insRaw >= 0 && insRaw - (ck + 1) < M;
    let isDel;
    let xs;
    let px;
    if (delValid && (!insValid || delRaw + 1 >= insRaw)) {
      isDel = true;
      xs = delRaw + 1;
      px = delRaw;
    } else {
      isDel = false;
      xs = insRaw;
      px = insRaw;
    }
    const snake = cx - xs;
    if (snake > 0) ops.push([KEEP, snake]);
    ops.push([isDel ? DELETE : INSERT, 1]);
    cx = px;
    ck = isDel ? ck - 1 : ck + 1;
    cd--;
  }
  if (cx > 0) ops.push([KEEP, cx]);
  ops.reverse();
  const runs = [];
  for (const op of ops) {
    const last = runs[runs.length - 1];
    if (last !== undefined && last.kind === op[0]) last.count += op[1];
    else runs.push({ kind: op[0], count: op[1] });
  }
  return runs;
}

/** A line as the patch writes it: its op, the line, a newline, and "%" on a line of its own when it had none. */
function written(op, line) {
  return line.endsWith('\n') ? op + line : op + line + '\n%\n';
}

/** make.fun's own patch of input.old into input.new (the header). */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const a = tokenize(input.old);
  const b = tokenize(input.new);
  const n = a.length;
  const m = b.length;
  // Intern every distinct line to an integer id (exact equality, no hashing).
  const ids = new Map();
  const intern = (lines) => {
    const out = new Int32Array(lines.length);
    for (let i = 0; i < lines.length; i++) {
      let id = ids.get(lines[i]);
      if (id === undefined) {
        id = ids.size;
        ids.set(lines[i], id);
      }
      out[i] = id;
    }
    return out;
  };
  const ai = intern(a);
  const bi = intern(b);
  // The common prefix, then the common suffix of what is left.
  let prefix = 0;
  while (prefix < n && prefix < m && ai[prefix] === bi[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && ai[n - 1 - suffix] === bi[m - 1 - suffix]) suffix++;
  const runs = [];
  if (prefix > 0) runs.push({ kind: KEEP, count: prefix });
  runs.push(...editRuns(ai.subarray(prefix, n - suffix), bi.subarray(prefix, m - suffix)));
  if (suffix > 0) runs.push({ kind: KEEP, count: suffix });

  // The change runs: each a stretch of deletions and insertions between two kept lines, at old line o and new line p.
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (const r of runs) {
    if (r.kind === KEEP) {
      o += r.count;
      p += r.count;
      continue;
    }
    let c = changes.at(-1);
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (r.kind === DELETE) {
      c.dels += r.count;
      o += r.count;
      deleted += r.count;
    } else {
      c.ins += r.count;
      p += r.count;
      inserted += r.count;
    }
  }

  // The hunks: change runs at most 2 * CONTEXT kept lines apart share one.
  const hunks = [];
  for (const c of changes) {
    const h = hunks.at(-1);
    const prev = h?.at(-1);
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }
  const out = [`${FORMAT} old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (const h of hunks) {
    const first = h[0];
    const last = h.at(-1);
    const oldStart = Math.max(0, first.o - CONTEXT);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(CONTEXT, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) out.push(written(KEEP, a[at]));
      for (let i = 0; i < c.dels; i++) out.push(written(DELETE, a[c.o + i]));
      for (let i = 0; i < c.ins; i++) out.push(written(INSERT, b[c.p + i]));
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out.push(written(KEEP, a[at]));
  }
  return out.join('');
}
