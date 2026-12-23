"""Relaxed price search for 13814: prices >= 0, each frozen V/W block must cost at least 1,
price never rises over g ticks.  Reader: first d scanners in series.  Sample screen."""
import sys, time
sys.path.insert(0, "/home/user/numlogic/claude/automata")
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog
from mach import rows_of, tick, iterate, comp_init, comp_step
import itertools, random

rows = rows_of(13814)
P, V, W = (29, 10, 23, 9, 20, 27), (23, 9, 21, 26, 29, 11), (15, 21, 27, 29, 11, 23)

def trace(x, d, nbits=None):
    """list of (state, bit) for the first nbits bits (default: shortest word) and the end state."""
    cs = comp_init(d); used = []
    for i in range(nbits if nbits is not None else x.bit_length()):
        b = (x >> i) & 1
        used.append((cs, b))
        cs, _ = comp_step(rows, cs, b)
    return used, cs

def block_rows(d, depth_words=3, pad=40):
    """For frozen words P_i w (w over V/W, up to depth_words letters) followed by any tail,
    the multiset of (state, bit) used on each V/W block.  The tail must not matter: checked with random tails."""
    out = set()
    rnd = random.Random(1)
    for i in range(6):
        for L in range(1, depth_words + 1):
            for w in itertools.product("VW", repeat=L):
                x = P[i]; ph = i; sh = 5
                for a in w:
                    x |= (V[ph] if a == "V" else W[ph]) << sh
                    ph = (ph + (2 if a == "V" else 3)) % 6; sh += 5
                vecs = set()
                for trial in range(6):
                    y = x | (rnd.getrandbits(pad) << sh)
                    used, _ = trace(y, d, sh)
                    last = used[sh - 5:sh]
                    v = {}
                    for k in last: v[k] = v.get(k, 0) + 1
                    vecs.add(tuple(sorted(v.items())))
                assert len(vecs) == 1, "block context depends on the tail"
                out |= vecs
    return out

def screen(d, g, N, wmax=None, quiet=False):
    t0 = time.time()
    cons = set()
    def vec(x):
        used, end = trace(x, d)
        v = {}
        for k in used: v[("w",) + k] = v.get(("w",) + k, 0) + 1
        v[("e", end, 0)] = 1
        return v
    cache = {}
    for x in range(1, 1 << N):
        y = iterate(rows, x, g)
        a = cache.get(y) or cache.setdefault(y, vec(y))
        b = cache.get(x) or cache.setdefault(x, vec(x))
        dd = dict(a)
        for k, c in b.items(): dd[k] = dd.get(k, 0) - c
        key = tuple(sorted((k, c) for k, c in dd.items() if c))
        if key: cons.add(key)
    blocks = block_rows(d)
    keys = sorted({k for r in cons for k, _ in r} | {("w",) + k for br in blocks for k, _ in br})
    idx = {k: i for i, k in enumerate(keys)}
    R, C, Vv, rhs = [], [], [], []
    r = 0
    for row in cons:
        for k, c in row: R.append(r); C.append(idx[k]); Vv.append(float(c))
        rhs.append(0.0); r += 1
    for br in blocks:                        # -cost <= -1
        for k, c in br: R.append(r); C.append(idx[("w",) + k]); Vv.append(-float(c))
        rhs.append(-1.0); r += 1
    A = coo_matrix((Vv, (R, C)), shape=(r, len(keys))).tocsr()
    res = linprog(np.ones(len(keys)), A_ub=A, b_ub=np.array(rhs), bounds=[(0, wmax)] * len(keys), method="highs")
    ok = res.status == 0
    if not quiet:
        print(f"depth {d} gap {g} N {N}: unknowns {len(keys)}, rows {len(cons)}+{len(blocks)} block rows, "
              f"{'FEASIBLE max price %.3f sum %.2f' % (max(res.x), res.fun) if ok else 'infeasible'} ({time.time()-t0:.0f}s)", flush=True)
    return ok, res, idx

if __name__ == "__main__":
    N = int(sys.argv[1])
    for d in [int(a) for a in sys.argv[2].split(",")]:
        for g in [int(a) for a in sys.argv[3].split(",")]:
            screen(d, g, N)
