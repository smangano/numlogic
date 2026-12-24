"""LP search for a potential on bit words of 14247, tested adversarially.

Potential: a nonnegative weight for each window of K cells (the word is
followed by zeros) and for each low prefix shorter than K.  Required: the
total drops by at least 1 over GAP ticks whenever those ticks stay off the
two cycles.  GAP 12 is the least common multiple of the cycle period 6 and
the period 4 of the five-cell patterns.  The all-zero window is given weight
0, so the potential does not depend on where the word ends.

Samples: every number below 2^BITS; each round adds violations found on
random orbits, on "crystals" (words built from 0 and the four five-cell
patterns, with a little noise) and on every number of one more width.

Usage: bitgram_cegis.py K GAP BITS ROUNDS [OUT.json]
"""
import sys, os, random, json
sys.path.insert(0, __file__.rsplit('/claude/', 1)[0])
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
from srs_14247 import CYC
from blocks_14247 import CODE

K, GAP, BITS, ROUNDS = map(int, sys.argv[1:5])
OUT = sys.argv[5] if len(sys.argv) > 5 else None
CYCS = set(CYC)

def Fw(w):
    """One tick on a low-first bit string without high zeros."""
    if not w: return '1'
    if w[0] == '1': y = w[1:]; pre = ''
    else: y = w[2:]; pre = '1'
    out = []; i = 0; n = len(y)
    while i < n:
        if y[i] == '0': out.append('0'); i += 1
        elif i + 1 < n and y[i + 1] == '1': out.append('10'); i += 2
        else: out.append('111'); i += 3
    return (pre + ''.join(out)).rstrip('0')

CYCW = {format(c, 'b')[::-1] if c else '' for c in CYC}
idx = {}
def grams(w):
    c = {}
    for j in range(1, min(K, len(w) + 1)):
        g = '<' + w[:j]; i = idx.setdefault(g, len(idx)); c[i] = c.get(i, 0) + 1
    s = w + '0' * (K - 1)
    for p in range(len(s) - K + 1):
        g = s[p:p + K]; i = idx.setdefault(g, len(idx)); c[i] = c.get(i, 0) + 1
    return c

def row(w):
    v = w
    for _ in range(GAP):
        if v in CYCW: return None
        v = Fw(v)
    if v in CYCW: return None
    d = grams(w)
    for j, c in grams(v).items(): d[j] = d.get(j, 0) - c
    return d

UNITS = ['0', '11110', '10100', '11100', '10111']
def crystal(rng):
    m = rng.randrange(3, 40); mode = rng.randrange(4)
    if mode == 0: u = rng.choice(UNITS[1:]); parts = [u] * m           # one phase
    elif mode == 1: parts = [rng.choice(UNITS[1:]) for _ in range(m)]   # random phases
    elif mode == 2: parts = [rng.choice(UNITS) for _ in range(m)]       # with gaps
    else:
        u, v = rng.choice(UNITS[1:]), rng.choice(UNITS[1:]); parts = [u, v] * (m // 2 + 1)
    w = ''.join(parts)
    if rng.random() < 0.7:                                              # noise
        w = list(w)
        for _ in range(rng.randrange(1, 4)):
            p = rng.randrange(len(w)); w[p] = rng.choice('01')
        w = ''.join(w)
    junk = ''.join(rng.choice('01') for _ in range(rng.randrange(0, 6)))
    return (junk + w).rstrip('0')

rows = {}
for x in range(1 << BITS):
    w = format(x, 'b')[::-1] if x else ''
    r = row(w)
    if r: rows[w] = r
rng = random.Random(9)
XW = BITS
for rnd in range(ROUNDS):
    n = len(idx); ws = list(rows)
    ri, ci, vi = [], [], []
    for i, w in enumerate(ws):
        for j, c in rows[w].items():
            if c: ri.append(i); ci.append(j); vi.append(-c)
    A = csr_matrix((vi, (ri, ci)), shape=(len(ws), n))
    bnd = [(0, None)] * n
    if '0' * K in idx: bnd[idx['0' * K]] = (0, 0)     # the all-zero window weighs nothing
    res = linprog(np.ones(n), A_ub=A, b_ub=-np.ones(len(ws)), bounds=bnd, method='highs')
    if res.status != 0:
        print(f'round {rnd}: {len(ws)} constraints, {n} weights: INFEASIBLE', flush=True); break
    x = res.x
    def bad(w):
        if w in rows: return False
        r = row(w)
        if not r: return False
        if any(j >= n for j in r) or sum(c * x[j] for j, c in r.items()) < 1 - 1e-7:
            rows[w] = r; return True
        return False
    v_rand = v_cry = v_ex = 0
    for _ in range(int(os.environ.get('N_ORB', 300))):
        w = ''.join(rng.choice('01') for _ in range(rng.choice([20, 40, 80, 160]))).rstrip('0')
        while w not in CYCW: v_rand += bad(w); w = Fw(w)
        w = crystal(rng)
        while w not in CYCW: v_cry += bad(w); w = Fw(w)
    XW = XW + 1 if XW < int(os.environ.get('XMAX', BITS + 4)) else BITS + 1
    for y in range(1 << (XW - 1), 1 << XW):
        v_ex += bad(format(y, 'b')[::-1])
    print(f'round {rnd}: {len(ws)} constraints, {n} weights, sum {x.sum():.1f}, max {x.max():.1f}; '
          f'violations: random orbits {v_rand}, crystals {v_cry}, all of width {XW}: {v_ex}', flush=True)
    if OUT:
        inv = {j: g for g, j in idx.items()}
        json.dump({'K': K, 'gap': GAP, 'round': rnd, 'violations': v_rand + v_cry + v_ex,
                   'weights': {inv[j]: float(x[j]) for j in range(n) if x[j] > 1e-9}}, open(OUT, 'w'), indent=1)
    if v_rand + v_cry + v_ex == 0: print('no violation found this round', flush=True)
