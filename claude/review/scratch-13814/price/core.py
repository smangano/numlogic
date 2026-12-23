import sys, time
sys.path.insert(0, "/home/user/numlogic/claude/automata")
import numpy as np
from scipy.optimize import linprog
from mach import rows_of, tick, iterate, comp_init, comp_step
code, d, g, N = [int(a) for a in sys.argv[1:5]]
rows = rows_of(code)
def vec(x):
    cs = comp_init(d); v = {}
    for i in range(x.bit_length()):
        b = (x >> i) & 1
        k = ("w", cs, b); v[k] = v.get(k, 0) + 1
        cs, _ = comp_step(rows, cs, b)
    k = ("e", cs, 0); v[k] = v.get(k, 0) + 1
    return v
cons = {}
for x in range(1, 1 << N):
    y = iterate(rows, x, g)
    a, b = vec(y), vec(x)
    dd = dict(a)
    for k, c in b.items(): dd[k] = dd.get(k, 0) - c
    key = tuple(sorted((k, c) for k, c in dd.items() if c))
    if key and key not in cons: cons[key] = (x, y)
keys = sorted({k for r in cons for k, _ in r}); idx = {k: i for i, k in enumerate(keys)}
def feasible(rs):
    A = np.zeros((len(rs), len(keys)))
    for i, r in enumerate(rs):
        for k, c in r: A[i, idx[k]] = c
    res = linprog(np.zeros(len(keys)), A_ub=A, b_ub=np.zeros(len(rs)), bounds=[((0, None) if k[0] == "e" else (1, None)) for k in keys], method="highs")
    return res.status == 0
rs = list(cons)
print("rows", len(rs), "unknowns", len(keys), "feasible", feasible(rs))
core = rs[:]
# quick shrink by halves, then one by one
step = len(core) // 2
while step >= 1:
    i = 0
    while i < len(core):
        trial = core[:i] + core[i + step:]
        if trial and not feasible(trial): core = trial
        else: i += step
    step //= 2
print("core size", len(core))
L = "ABC"
def nm(k):
    return k[0] + "".join("-" if q < 0 else L[q] for q in k[1]) + (str(k[2]) if k[0] == "w" else "")
for r in core:
    x, y = cons[r]
    print(f" x={x} ({format(x,'b')[::-1]}) -> {y} ({format(y,'b')[::-1]})  diff:", " ".join(f"{'+' if c > 0 else ''}{c}*{nm(k)}" for k, c in r))
