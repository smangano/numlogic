import sys, time
sys.path.insert(0, "/home/user/numlogic/claude/automata")
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from mach import rows_of, tick, iterate, comp_init, comp_step
from blk import block_rows, trace
from rem import peel, END
d, g, N = [int(a) for a in sys.argv[1:4]]
rows = rows_of(13814)
def vec(x):
    used, end = trace(x, d); v = {}
    for k in used: v[("w",) + k] = v.get(("w",) + k, 0) + 1
    v[("e", end, 0)] = 1
    return v
cons = {}
for x in range(1, 1 << N):
    y = iterate(rows, x, g)
    a, b = vec(y), vec(x)
    dd = dict(a)
    for k, c in b.items(): dd[k] = dd.get(k, 0) - c
    key = tuple(sorted((k, c) for k, c in dd.items() if c))
    if key and key not in cons: cons[key] = (x, y)
blocks = [tuple(sorted((("w",) + k, -c) for k, c in br)) for br in block_rows(d)]
keys = sorted({k for r in cons for k, _ in r} | {k for br in blocks for k, _ in br}); idx = {k: i for i, k in enumerate(keys)}
def feasible(rs):
    R, C, V, rhs = [], [], [], []
    for i, r in enumerate(rs + blocks):
        for k, c in r: R.append(i); C.append(idx[k]); V.append(float(c))
        rhs.append(0.0 if i < len(rs) else -1.0)
    A = coo_matrix((V, (R, C)), shape=(len(rhs), len(keys))).tocsr()
    return linprog(np.zeros(len(keys)), A_ub=A, b_ub=np.array(rhs), bounds=[(0, None)] * len(keys), method="highs").status == 0
rs = list(cons)
print("rows", len(rs), "feasible", feasible(rs), flush=True)
core = rs[:]
step = len(core) // 2
while step >= 1:
    i = 0
    while i < len(core):
        trial = core[:i] + core[i + step:]
        if not feasible(trial): core = trial
        else: i += step
    step //= 2
print("core size", len(core))
def show(x):
    r = peel(x)
    s = format(x, 'b')[::-1]
    if r is None: return f"{x} [{s}]"
    w, i, u = r
    return f"{x} [P{w} ph{i} | {format(u,'b')[::-1] if u else ''}{' END' if (u < 2 or u == END[i]) else ''}]"
for r in core:
    x, y = cons[r]
    print("  ", show(x), " -> ", show(y))
