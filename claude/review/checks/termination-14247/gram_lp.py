"""LP search for a potential on block words: a nonnegative weight per k-gram
of blocks (with end markers), total weight dropping by at least the number
of ticks on every sampled step off the cycles.  Infeasible on a sample
refutes the family; feasible is only a candidate.

With GAP m the drop is required over m consecutive steps that stay off the
cycles.

Usage: gram_lp.py K MAXLEN [RANDOM_ORBITS [GAP]]
"""
import sys, random, itertools
sys.path.insert(0, __file__.rsplit('/claude/', 1)[0])
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
from parts_14247 import macro, CYCW

K = int(sys.argv[1]); L = int(sys.argv[2]); NR = int(sys.argv[3]) if len(sys.argv) > 3 else 0
GAP = int(sys.argv[4]) if len(sys.argv) > 4 else 1
idx = {}
def grams(w):
    s = '<' * (K - 1) + w + '>' * (K - 1)
    c = {}
    for i in range(len(s) - K + 1):
        g = s[i:i + K]; j = idx.setdefault(g, len(idx)); c[j] = c.get(j, 0) + 1
    return c

words = set()
for n in range(0, L + 1):
    for t in itertools.product('abc', repeat=n):
        w = ''.join(t)
        if not w.endswith('a'): words.add(w)
rng = random.Random(7)
for _ in range(NR):
    w = ''.join(rng.choice('abc') for _ in range(rng.randrange(L, 4 * L))).rstrip('a')
    while w not in CYCW: words.add(w); w, k = macro(w)
rows = []
for w in words:
    if w in CYCW: continue
    v, k = w, 0
    for _ in range(GAP):
        if v in CYCW: break
        v, kk = macro(v); k += kk
    else:
        pass
    if v in CYCW and GAP > 1: continue
    a = grams(w); b = grams(v)
    d = dict(a)
    for j, c in b.items(): d[j] = d.get(j, 0) - c
    rows.append((d, k))
n = len(idx)
A = lil_matrix((len(rows), n)); bvec = np.zeros(len(rows))
for i, (d, k) in enumerate(rows):
    for j, c in d.items(): A[i, j] = -c
    bvec[i] = -k
res = linprog(np.ones(n), A_ub=A.tocsr(), b_ub=bvec, bounds=[(0, None)] * n, method='highs')
print(f'K={K} gap {GAP} words {len(rows)} grams {n}:', res.message)
if res.status == 0:
    inv = {j: g for g, j in idx.items()}
    for j in range(n):
        if res.x[j] > 1e-9: print(f'  {inv[j]} {res.x[j]:.3f}')
