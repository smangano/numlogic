"""First test past additive prices: is there a TROPICAL price P = max(P1, ..., Pk) of k level-3 additive prices that
falls by at least 1 on every successful period of real inputs with up to NMAX bits, while max_j Pj grows along every
loop family given (the necessary part of "bounded below" that the loop families force)?  Mixed-integer program:
period i is certified by component z_i (P_{z_i}(w) >= P_l(M w) + 1 for every l); charges in [-B, B].
usage: python3 -B claude/review/checks/q-prices/tropical.py NMAX K B1 [B2 ...] [--limit SECONDS] [--test NMAX2]
--test NMAX2 evaluates a candidate on every real period with up to NMAX2 bits.
A feasible answer is only a candidate (finite data, lower bound not fully imposed); an infeasible one excludes every
such price with these periods and families (charges scaled into [-B, B] lose nothing when B is large enough)."""
import sys, time
from collections import Counter
import numpy as np, scipy.sparse as sp
from scipy.optimize import milp, LinearConstraint, Bounds
from verify import items, family
from search import real_periods

args = sys.argv[1:]
limit = float(args[args.index("--limit") + 1]) if "--limit" in args else 60
pos = [a for i, a in enumerate(args) if not a.startswith("--") and (i == 0 or not args[i - 1].startswith("--"))]
nmax, K, fams = int(pos[0]), int(pos[1]), [int(b) for b in pos[2:]]
t0 = time.time()
P = real_periods(nmax)
loops = [family(b, False)[0] for b in fams]
src = [Counter(items(w)[0]) for _, _, w, _ in P]; dst = [Counter(items(img)[0]) for _, _, _, img in P]
keys = sorted({e for c in src + dst + loops for e in c}, key=repr); idx = {e: i for i, e in enumerate(keys)}
E, m, q = len(keys), len(P), len(loops)
vec = lambda c: (np.array([idx[e] for e in c]), np.array(list(c.values()), dtype=float))
B = 50.0; BIG = B * 2 * max(sum(c.values()) for c in src + dst + loops) + 2
# variables: K blocks of E charges, then m*K binaries (period i certified by j), then q*K binaries (loop f grows under j)
nv = K * E + m * K + q * K
zi = lambda i, j: K * E + i * K + j
gf = lambda f, j: K * E + m * K + f * K + j
rows, cols, vals, lo, hi = [], [], [], [], []
r = 0
def add(entries, lower):
    global r
    for c, v in entries: rows.append(r); cols.append(c); vals.append(v)
    lo.append(lower); hi.append(np.inf); r += 1
for i in range(m):
    si, sv = vec(src[i]); di, dv = vec(dst[i])
    for j in range(K):
        for l in range(K):          # P_j(w) - P_l(Mw) >= 1 - BIG * (1 - z_ij)
            add([(j * E + e, v) for e, v in zip(si, sv)] + [(l * E + e, -v) for e, v in zip(di, dv)] + [(zi(i, j), -BIG)], 1 - BIG)
    add([(zi(i, j), 1.0) for j in range(K)], 1)                        # some component certifies period i
for f in range(q):
    li, lv = vec(loops[f])
    for j in range(K):              # loop charge under j >= -BIG * (1 - g_fj)
        add([(j * E + e, v) for e, v in zip(li, lv)] + [(gf(f, j), -BIG)], -BIG)
    add([(gf(f, j), 1.0) for j in range(K)], 1)
Acon = sp.csr_matrix((vals, (rows, cols)), shape=(r, nv))
integ = np.concatenate([np.zeros(K * E), np.ones(m * K + q * K)])
lb = np.concatenate([np.full(K * E, -B), np.zeros(m * K + q * K)]); ub = np.concatenate([np.full(K * E, B), np.ones(m * K + q * K)])
lb[zi(0, 0)] = 1                    # symmetry: component 0 certifies the first period
res = milp(c=np.zeros(nv), constraints=[LinearConstraint(Acon, np.array(lo), np.array(hi))], integrality=integ,
           bounds=Bounds(lb, ub), options={"time_limit": limit})
print("real periods up to %d bits: %d; item types %d; K = %d; families %s" % (nmax, m, E, K, fams))
print("result: %s  (%.0f s)" % (res.message, time.time() - t0))
if res.x is not None:
    x = res.x; C = [x[j * E:(j + 1) * E] for j in range(K)]
    val = lambda c, j: sum(v * C[j][idx[e]] for e, v in c.items())
    worst = min(max(val(src[i], j) for j in range(K)) - max(val(dst[i], j) for j in range(K)) for i in range(m))
    split = Counter(int(np.argmax([x[zi(i, j)] for j in range(K)])) for i in range(m))
    print("candidate: smallest drop of max over all periods %.3f; periods certified by each component %s" % (worst, dict(split)))
    print("loop charges by component:", [[round(float(val(c, j)), 3) for j in range(K)] for c in loops])
    if "--test" in args:
        n2 = int(args[args.index("--test") + 1]); P2 = real_periods(n2)
        bad = Counter()
        for n, x, w, img in P2:
            a, b = Counter(items(w)[0]), Counter(items(img)[0])
            if any(e not in idx for e in list(a) + list(b)): bad["new item type", n] += 1; continue
            if max(val(a, j) for j in range(K)) - max(val(b, j) for j in range(K)) < 1 - 1e-6: bad["no drop", n] += 1
        print("candidate on all %d real periods up to %d bits: failures by kind and width %s" % (len(P2), n2, dict(sorted(bad.items()))))
