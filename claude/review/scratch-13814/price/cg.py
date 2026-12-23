"""Constraint generation for a price read by the first d scanners in series."""
import sys, time, subprocess, struct
sys.path.insert(0, "/home/user/numlogic/claude/automata")
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog
from mach import rows_of, tick, iterate, comp_init, comp_step

code, d, g, N0, N1 = [int(a) for a in sys.argv[1:6]]
wmax = float(sys.argv[6]) if len(sys.argv) > 6 else None
rows = rows_of(code)
S = 4 ** d

def sid(cs):
    v = 0
    for q in cs: v = v * 4 + (q + 1)
    return v

def vec(x):
    cs = comp_init(d); v = {}
    for i in range(x.bit_length()):
        b = (x >> i) & 1
        k = sid(cs) * 2 + b
        v[k] = v.get(k, 0) + 1
        cs, _ = comp_step(rows, cs, b)
    k = 2 * S + sid(cs)
    v[k] = v.get(k, 0) + 1
    return v

def row(x):
    a, b = vec(iterate(rows, x, g)), vec(x)
    dd = dict(a)
    for k, c in b.items(): dd[k] = dd.get(k, 0) - c
    return tuple(sorted((k, c) for k, c in dd.items() if c))

cons = set()
for x in range(1, 1 << N0):
    r = row(x)
    if r: cons.add(r)
t0 = time.time()
it = 0
while True:
    it += 1
    cols = sorted({k for r in cons for k, _ in r})
    cidx = {k: i for i, k in enumerate(cols)}
    R, C, V = [], [], []
    for i, r in enumerate(cons):
        for k, c in r:
            R.append(i); C.append(cidx[k]); V.append(float(c))
    A = coo_matrix((V, (R, C)), shape=(len(cons), len(cols))).tocsr()
    bounds = [((1, wmax) if k < 2 * S else (0, wmax)) for k in cols]
    res = linprog(np.ones(len(cols)), A_ub=A, b_ub=np.zeros(len(cons)), bounds=bounds, method="highs")
    if res.status != 0:
        print(f"iteration {it}: INFEASIBLE with {len(cons)} rows, {len(cols)} unknowns ({time.time()-t0:.0f}s)", flush=True)
        break
    W = np.ones(3 * S); W[2 * S:] = 0.0
    for k, i in cidx.items(): W[k] = res.x[i]
    W.tofile("w.bin")
    outp = subprocess.run(["./viol", str(code), str(d), str(g), "1", str(N1), "w.bin", "4000"], capture_output=True, text=True)
    lines = outp.stdout.strip().split("\n")
    tot = lines[-1]
    vx = [int(l.split()[1]) for l in lines if l.startswith("V ")]
    pw = [res.x[i] for k, i in cidx.items() if k < 2 * S]
    print(f"iteration {it}: rows {len(cons)}, unknowns {len(cols)}, max price {max(pw):.3f}, sum {res.fun:.1f}; {tot} ({time.time()-t0:.0f}s)", flush=True)
    if not vx:
        print("NO VIOLATION up to", N1, "bits")
        np.save(f"sol_{code}_{d}_{g}.npy", W)
        break
    before = len(cons)
    for x in vx:
        r = row(x)
        if r: cons.add(r)
    if len(cons) == before:
        print("no new rows (numerical tie); stopping"); break
