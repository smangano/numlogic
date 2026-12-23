"""Sample LP for a potential summed along the time line of one tape cell (lab frame).
Context of cell p at tick t: scanner state arriving at p, and the bits of cells p..p+d-1 at tick t.
Rows: price(column p+g) <= price(column p) for every column beyond the seed;
      price(column p) >= (ticks cell p spends inside frozen blocks)/5 - C0."""
import sys, time
sys.path.insert(0, "/home/user/numlogic/claude/machines")
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog
from show import dec, step
from rem import peel, END
T = dec(13814, 3)
d, g, N = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
C0 = float(sys.argv[4]) if len(sys.argv) > 4 else 6.0
NX = {(s, b): T[s, b][0] for s in range(3) for b in range(2)}
OUT = {(s, b): T[s, b][1] for s in range(3) for b in range(2)}
def spacetime(x, extra):
    """rows[t] = (dict cell->bit, list of (cell,state) visited) in lab coordinates; blocks[t]; stops `extra` ticks after the first exact ending"""
    n = x.bit_length()
    tape = {i: 1 for i in range(n) if (x >> i) & 1}
    hist = []; t = 0; end_at = None
    while True:
        # read off the integer in the F frame to count frozen blocks
        top = max(tape) if tape else t - 1
        val = 0
        for c, b in tape.items(): val |= 1 << (c - t)
        r = peel(val)
        blocks = 0
        if r is not None:
            ws, i, u = r; blocks = 1 + len(ws)
            if end_at is None and (u < 2 or u == END[i]): end_at = t
        if end_at is None and val <= 1: end_at = t
        # scan
        s = 0; c = t; states = {}
        new = {}
        while c <= top or s != 2:
            b = tape.get(c, 0)
            states[c] = s
            o = OUT[(s, b)]
            if o: new[c] = 1
            s = NX[(s, b)]; c += 1
        hist.append((dict(tape), states, blocks, top))
        new.pop(t, None)      # the first output bit is dropped (cell t dies)
        tape = new; t += 1
        if end_at is not None and t > end_at + extra: break
        if t > 5000: raise RuntimeError("no ending")
    return n, hist
def ctx(hist, p, t):
    tape, states, blocks, top = hist[t]
    s = states.get(p, 2)
    w = 0
    for j in range(d): w |= tape.get(p + j, 0) << j
    return s * (1 << d) + w
K = 3 << d
rows = {}; low = {}
t0 = time.time()
for x in range(2, 1 << N):
    n, hist = spacetime(x, 14)
    tmax = len(hist) - 1
    vecs = {}
    for p in range(n, tmax + 1):
        v = {}
        lam = 0
        for t in range(0, p + 1):
            k = ctx(hist, p, t)
            if k == 2 * (1 << d): continue      # state C on an all-zero window: inert
            v[k] = v.get(k, 0) + 1
            if hist[t][2] >= 1 and p - t < 5 * hist[t][2]: lam += 1
        vecs[p] = (v, lam)
    for p in range(n, tmax + 1 - g):
        a, _ = vecs[p + g]; b, lam = vecs[p]
        dd = dict(a)
        for k, c in b.items(): dd[k] = dd.get(k, 0) - c
        key = tuple(sorted((k, c) for k, c in dd.items() if c))
        if key: rows[key] = (x, p)
    for p in range(n, tmax + 1):
        v, lam = vecs[p]
        if lam / 5 - C0 > 0:
            key = tuple(sorted(v.items()))
            if key not in low or low[key][0] < lam: low[key] = (lam, x, p)
print(f"d={d} g={g} N={N}: {len(rows)} non-increase rows, {len(low)} lower-bound rows ({time.time()-t0:.0f}s)", flush=True)
cols = sorted({k for r in rows for k, _ in r} | {k for r in low for k, _ in r}); cidx = {k: i for i, k in enumerate(cols)}
R, Cc, Vv, rhs = [], [], [], []
i = 0
for r in rows:
    for k, c in r: R.append(i); Cc.append(cidx[k]); Vv.append(float(c))
    rhs.append(0.0); i += 1
for r, (lam, x, p) in low.items():
    for k, c in r: R.append(i); Cc.append(cidx[k]); Vv.append(-float(c))
    rhs.append(-(lam / 5 - C0)); i += 1
A = coo_matrix((Vv, (R, Cc)), shape=(i, len(cols))).tocsr()
res = linprog(np.ones(len(cols)), A_ub=A, b_ub=np.array(rhs), bounds=[(0, None)] * len(cols), method="highs")
print("status", res.status, res.message[:60])
if res.status == 0:
    print(f"FEASIBLE: {len(cols)} contexts, max price {max(res.x):.3f}, sum {res.fun:.3f}")
    names = "ABC"
    for k, j in sorted(cidx.items()):
        if res.x[j] > 1e-9: print(f"   state {names[k >> d]} window {format(k & ((1<<d)-1), '0%db' % d)[::-1]}: {res.x[j]:.3f}")
if res.status != 0 and len(sys.argv) > 5:
    allrows = [(r, 0.0, rows[r]) for r in rows] + [(tuple((k, -c) for k, c in r), -(low[r][0] / 5 - C0), low[r][1:]) for r in low]
    def feas(rs):
        R, Cc, Vv, rhs = [], [], [], []
        for i, (r, b, _) in enumerate(rs):
            for k, c in r: R.append(i); Cc.append(cidx[k]); Vv.append(float(c))
            rhs.append(b)
        A = coo_matrix((Vv, (R, Cc)), shape=(len(rs), len(cols))).tocsr()
        return linprog(np.zeros(len(cols)), A_ub=A, b_ub=np.array(rhs), bounds=[(0, None)] * len(cols), method="highs").status == 0
    core = allrows[:]
    stepn = len(core) // 2
    while stepn >= 1:
        i = 0
        while i < len(core):
            trial = core[:i] + core[i + stepn:]
            if not feas(trial): core = trial
            else: i += stepn
        stepn //= 2
    print("core size", len(core))
    names = "ABC"
    for r, b, (x, p) in core:
        print(f"  seed {x} column {p}: " + " ".join(f"{c:+d}*{names[k >> d]}{format(k & ((1<<d)-1), '0%db' % d)[::-1]}" for k, c in r) + f" <= {b:.2f}")
