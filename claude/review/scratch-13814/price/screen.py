"""Sample screen: can a price whose reader is the first d scanners in series
(optionally times a window of the last m input bits) be non-increasing over
g ticks on every x below 2^N?  Linear program in the prices only."""
import sys, time
sys.path.insert(0, "/home/user/numlogic/claude/automata")
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog
from mach import rows_of, tick, iterate, comp_init, comp_step


def reader_states(rows, d, m, x):
    """List of (state, bit) used on the shortest word of x, and the end state."""
    cs = comp_init(d); win = 0; used = []
    mask = (1 << m) - 1
    for i in range(x.bit_length()):
        b = (x >> i) & 1
        used.append(((cs, win), b))
        cs, _ = comp_step(rows, cs, b)
        if m: win = ((win << 1) | b) & mask
    return used, (cs, win)


def screen(code, d, m, g, N, wmax=None, quiet=False):
    rows = rows_of(code)
    t0 = time.time()
    pidx, eidx = {}, {}
    R, C, V = [], [], []
    seen = set(); r = 0
    cache = {}
    def vec(x):
        v = cache.get(x)
        if v is None:
            used, end = reader_states(rows, d, m, x)
            v = {}
            for k in used:
                j = pidx.setdefault(k, len(pidx))
                v[("p", j)] = v.get(("p", j), 0) + 1
            j = eidx.setdefault(end, len(eidx))
            v[("e", j)] = v.get(("e", j), 0) + 1
            cache[x] = v
        return v
    rowsl = []
    for x in range(1, 1 << N):
        y = iterate(rows, x, g)
        a, b = vec(y), vec(x)
        diff = dict(a)
        for k, c in b.items():
            diff[k] = diff.get(k, 0) - c
        key = tuple(sorted((k, c) for k, c in diff.items() if c))
        if key and key not in seen:
            seen.add(key); rowsl.append(key)
    npv = len(pidx)
    for r, key in enumerate(rowsl):
        for (kind, j), c in key:
            R.append(r); C.append(j if kind == "p" else npv + j); V.append(float(c))
    nv = npv + len(eidx)
    A = coo_matrix((V, (R, C)), shape=(len(rowsl), nv)).tocsr()
    res = linprog(np.ones(nv), A_ub=A, b_ub=np.zeros(len(rowsl)),
                  bounds=[(1, wmax)] * npv + [(0, wmax)] * len(eidx), method="highs")
    ok = res.status == 0
    if not quiet:
        print(f"code {code} depth {d} window {m} gap {g} N {N}: reader pairs {npv}, ends {len(eidx)}, rows {len(rowsl)}, "
              f"{'FEASIBLE max price %.3f' % max(res.x[:npv]) if ok else 'infeasible'} ({time.time()-t0:.0f}s)", flush=True)
    return ok, (res.x if ok else None), pidx, eidx


if __name__ == "__main__":
    code = int(sys.argv[1]); N = int(sys.argv[2])
    ds = [int(a) for a in sys.argv[3].split(",")]
    ms = [int(a) for a in sys.argv[4].split(",")]
    gs = [int(a) for a in sys.argv[5].split(",")]
    for d in ds:
        for m in ms:
            for g in gs:
                screen(code, d, m, g, N)
