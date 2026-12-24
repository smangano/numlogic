"""Counterexample-guided version of gram_lp.py: solve the LP on a sample,
test the weights on fresh random orbits, add the violations, repeat.

Each round also tests every word of one length between MAXLEN+1 and XMAX.

Usage: [N_ORB=300] [XMAX=MAXLEN+1] gram_cegis.py K GAP MAXLEN ROUNDS [OUT.json]
"""
import sys, os, random, itertools, json
sys.path.insert(0, __file__.rsplit('/claude/', 1)[0])
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
from parts_14247 import macro, CYCW

K, GAP, L, ROUNDS = map(int, sys.argv[1:5])
OUT = sys.argv[5] if len(sys.argv) > 5 else None
XMAX = int(os.environ.get('XMAX', L + 1))
idx = {}
def grams(w):
    s = '<' * (K - 1) + w + '>' * (K - 1)
    c = {}
    for i in range(len(s) - K + 1):
        g = s[i:i + K]; j = idx.setdefault(g, len(idx)); c[j] = c.get(j, 0) + 1
    return c

def row(w):
    """(difference vector, ticks) for GAP steps from w, or None near a cycle."""
    v, k = w, 0
    for _ in range(GAP):
        if v in CYCW: return None
        v, kk = macro(v); k += kk
    if v in CYCW: return None
    d = grams(w)
    for j, c in grams(v).items(): d[j] = d.get(j, 0) - c
    return d, k

rows = {}
for n in range(0, L + 1):
    for t in itertools.product('abc', repeat=n):
        w = ''.join(t)
        if w.endswith('a'): continue
        r = row(w)
        if r: rows[w] = r
rng = random.Random(7)
for rnd in range(ROUNDS):
    n = len(idx); ws = list(rows)
    A = lil_matrix((len(ws), n)); b = np.zeros(len(ws))
    for i, w in enumerate(ws):
        d, k = rows[w]
        for j, c in d.items(): A[i, j] = -c
        b[i] = -k
    res = linprog(np.ones(n), A_ub=A.tocsr(), b_ub=b, bounds=[(0, None)] * n, method='highs')
    if res.status != 0:
        print(f'round {rnd}: {len(ws)} constraints, {n} grams: INFEASIBLE'); break
    x = res.x
    # test on fresh orbits
    new = 0; tested = 0; worst = 0
    for _ in range(int(os.environ.get('N_ORB', 300))):
        m = rng.choice([12, 20, 40, 80, 160])
        p = rng.choice([(1, 1, 1), (3, 1, 1), (1, 3, 1), (1, 1, 3), (0, 1, 1), (1, 0, 1), (1, 1, 0)])
        w = ''.join(rng.choices('abc', weights=p, k=m)).rstrip('a')
        while w not in CYCW:
            if w not in rows:
                r = row(w)
                if r:
                    tested += 1
                    d, k = r
                    val = sum(c * (x[j] if j < n else 0.0) for j, c in d.items())
                    if val < k - 1e-7 or any(j >= n for j in d):
                        rows[w] = r; new += 1; worst = min(worst, val - k)
            w, _ = macro(w)
    # and on every word of one more length, cycling through L+1 .. XMAX
    XL = L + 1 + rnd % max(1, XMAX - L)
    xnew = 0
    for t in itertools.product('abc', repeat=XL):
        if t[-1] == 'a': continue
        w = ''.join(t)
        if w in rows: continue
        r = row(w)
        if not r: continue
        d, k = r
        if any(j >= n for j in d) or sum(c * x[j] for j, c in d.items()) < k - 1e-7:
            rows[w] = r; xnew += 1
    print(f'round {rnd}: {len(ws)} constraints, {n} grams, sum of weights {x.sum():.2f}; '
          f'fresh steps {tested}, violations {new}, worst {worst:.2f}; '
          f'all words of length {XL}: violations {xnew}', flush=True)
    new += xnew
    if OUT:
        inv = {j: g for g, j in idx.items()}
        json.dump({'K': K, 'gap': GAP, 'round': rnd, 'violations': new,
                   'weights': {inv[j]: float(x[j]) for j in range(n) if x[j] > 1e-9}}, open(OUT, 'w'), indent=1)
    if new == 0:
        inv = {j: g for g, j in idx.items()}
        wts = {inv[j]: round(float(x[j]), 6) for j in range(n) if x[j] > 1e-9}
        print(json.dumps(wts, indent=0))
        if OUT: json.dump({'K': K, 'gap': GAP, 'weights': wts}, open(OUT, 'w'), indent=1)
        break
