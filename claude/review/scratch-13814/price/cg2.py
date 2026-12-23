"""Constraint generation for the relaxed price on 13814 (prices >= 0, frozen blocks cost >= 1)."""
import sys, time, subprocess
sys.path.insert(0, "/home/user/numlogic/claude/automata")
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog
from mach import rows_of, tick, iterate, comp_init, comp_step
from blk import block_rows, trace

code = 13814
d, g, N0, N1 = [int(a) for a in sys.argv[1:5]]
wmax = float(sys.argv[5]) if len(sys.argv) > 5 and sys.argv[5] != "-" else None
rows = rows_of(code)
S = 4 ** d
def sid(cs):
    v = 0
    for q in cs: v = v * 4 + (q + 1)
    return v
def vec(x):
    used, end = trace(x, d)
    v = {}
    for cs, b in used:
        k = sid(cs) * 2 + b; v[k] = v.get(k, 0) + 1
    v[2 * S + sid(end)] = 1
    return v
def row(x):
    a, b = vec(iterate(rows, x, g)), vec(x)
    dd = dict(a)
    for k, c in b.items(): dd[k] = dd.get(k, 0) - c
    return tuple(sorted((k, c) for k, c in dd.items() if c))
blocks = [tuple(sorted((sid(cs) * 2 + b, c) for (cs, b), c in br)) for br in block_rows(d)]
cons = set()
for x in range(1, 1 << N0):
    r = row(x)
    if r: cons.add(r)
t0 = time.time(); it = 0
while True:
    it += 1
    cols = sorted({k for r in cons for k, _ in r} | {k for br in blocks for k, _ in br})
    cidx = {k: i for i, k in enumerate(cols)}
    R, C, V, rhs = [], [], [], []
    i = 0
    for r in cons:
        for k, c in r: R.append(i); C.append(cidx[k]); V.append(float(c))
        rhs.append(0.0); i += 1
    for br in blocks:
        for k, c in br: R.append(i); C.append(cidx[k]); V.append(-float(c))
        rhs.append(-1.0); i += 1
    A = coo_matrix((V, (R, C)), shape=(i, len(cols))).tocsr()
    res = linprog(np.ones(len(cols)), A_ub=A, b_ub=np.array(rhs), bounds=[(0, wmax)] * len(cols), method="highs")
    if res.status != 0:
        print(f"iteration {it}: INFEASIBLE with {len(cons)} rows, {len(cols)} unknowns ({time.time()-t0:.0f}s)", flush=True); break
    Wt = np.zeros(3 * S)
    for k, j in cidx.items(): Wt[k] = res.x[j]
    Wt.tofile(f"w_{d}_{g}.bin")
    outp = subprocess.run(["./viol", str(code), str(d), str(g), "1", str(N1), f"w_{d}_{g}.bin", "6000"], capture_output=True, text=True)
    lines = outp.stdout.strip().split("\n")
    vx = [int(l.split()[1]) for l in lines if l.startswith("V ")]
    print(f"iteration {it}: rows {len(cons)}, unknowns {len(cols)}, max price {max(res.x):.3f}, sum {res.fun:.2f}; {lines[-1]} ({time.time()-t0:.0f}s)", flush=True)
    if not vx:
        print("NO VIOLATION up to", N1, "bits"); np.save(f"sol2_{d}_{g}.npy", Wt); break
    before = len(cons)
    for x in vx:
        r = row(x)
        if r: cons.add(r)
    if len(cons) == before:
        print("no new rows (numerical tie); stopping"); np.save(f"sol2_{d}_{g}.npy", Wt); break
