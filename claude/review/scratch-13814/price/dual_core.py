import sys, time
import numpy as np
from scipy.optimize import linprog
from dual import DU, col
from dual_lp import reader
d, k, N = [int(a) for a in sys.argv[1:4]]
rows = {}
for x in range(1, 1 << N):
    n = x.bit_length(); sig = "A"; cols = []
    for p in range(3 * n + 30):
        if p >= n: cols.append((p, sig))
        sig = col(sig, (x >> p) & 1)
    vs = [(p, s, reader(s, d)) for p, s in cols]
    for i in range(len(vs) - k):
        a, b = vs[i + k][2], vs[i][2]
        dd = dict(a)
        for kk, c in b.items(): dd[kk] = dd.get(kk, 0) - c
        key = tuple(sorted((kk, c) for kk, c in dd.items() if c))
        if key and key not in rows: rows[key] = (x, vs[i][0], vs[i][1].lstrip("C"), vs[i + k][1].lstrip("C"))
keys = sorted({kk for r in rows for kk, _ in r}); idx = {kk: i for i, kk in enumerate(keys)}
def feasible(rs):
    A = np.zeros((len(rs), len(keys)))
    for i, r in enumerate(rs):
        for kk, c in r: A[i, idx[kk]] = c
    res = linprog(np.zeros(len(keys)), A_ub=A, b_ub=np.zeros(len(rs)), bounds=[((0, None) if kk[0] == "e" else (1, None)) for kk in keys], method="highs")
    return res.status == 0
rs = list(rows)
print("rows", len(rs), "feasible", feasible(rs))
# greedy core
core = rs[:]
i = 0
while i < len(core):
    trial = core[:i] + core[i + 1:]
    if not feasible(trial): core = trial
    else: i += 1
print("core size", len(core))
for r in core:
    x, p, a, b = rows[r]
    print(f" seed {x} column {p}: '{a}' -> '{b}'   diff:", " ".join(f"{'+' if c > 0 else ''}{c}*{kk[0]}{''.join(map(str, kk[1]))}{kk[2]}" for kk, c in r))
