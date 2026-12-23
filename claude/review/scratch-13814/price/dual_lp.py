"""Sample search for a price on the column words of 13814.
Reader: d fresh columns in series (2^d memories), read from the oldest tick.
Price = sum of weights over the letters after the leading C's, plus an end charge.
Constraint: price(column p+k) <= price(column p) for every seed below 2^N and every p >= width."""
import sys, time
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog
from dual import DU, col

def reader(sig, d):
    """counts of (memory tuple, letter) over the active part, and the end memory."""
    mem = [0] * d; v = {}; active = False
    for s in sig:
        if not active:
            if s == 'C': continue
            active = True
        key = ("w", tuple(mem), s)
        v[key] = v.get(key, 0) + 1
        cur = s
        for j in range(d):
            cur, mem[j] = DU[mem[j], cur]
    ek = ("e", tuple(mem), "")
    v[ek] = v.get(ek, 0) + 1
    return v

def run(d, k, N, extra=40, wmax=None, verbose=True):
    t0 = time.time()
    rows = set()
    for x in range(1, 1 << N):
        n = x.bit_length()
        sig = "A"; cols = []
        for p in range(3 * n + extra):
            if p >= n: cols.append(sig)
            sig = col(sig, (x >> p) & 1)
        vs = [reader(s, d) for s in cols]
        for i in range(len(vs) - k):
            a, b = vs[i + k], vs[i]
            dd = dict(a)
            for kk, c in b.items(): dd[kk] = dd.get(kk, 0) - c
            key = tuple(sorted((kk, c) for kk, c in dd.items() if c))
            if key: rows.add(key)
    keys = sorted({kk for r in rows for kk, _ in r})
    idx = {kk: i for i, kk in enumerate(keys)}
    R, C, V = [], [], []
    for i, r in enumerate(rows):
        for kk, c in r:
            R.append(i); C.append(idx[kk]); V.append(float(c))
    A = coo_matrix((V, (R, C)), shape=(len(rows), len(keys))).tocsr()
    bounds = [((0, wmax) if kk[0] == "e" else (1, wmax)) for kk in keys]
    res = linprog(np.ones(len(keys)), A_ub=A, b_ub=np.zeros(len(rows)), bounds=bounds, method="highs")
    ok = res.status == 0
    if verbose:
        mx = max(res.x[i] for kk, i in idx.items() if kk[0] != "e") if ok else 0
        print(f"depth {d} gap {k} N {N}: unknowns {len(keys)}, rows {len(rows)}, {'FEASIBLE max weight %.3f sum %.1f' % (mx, res.fun) if ok else 'infeasible'} ({time.time()-t0:.0f}s)", flush=True)
    return ok, res, idx

if __name__ == "__main__":
    N = int(sys.argv[1])
    for d in [int(a) for a in sys.argv[2].split(",")]:
        for k in [int(a) for a in sys.argv[3].split(",")]:
            run(d, k, N)
