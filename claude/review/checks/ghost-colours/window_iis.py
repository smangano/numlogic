# Small infeasible subset of real orbit steps for the window energy (exact lower bound on Inv_M).
# usage: window_iis.py START m p N M
import sys, collections, json, numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
import gcore
start, m, p, N, M = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
FAC = {int(k): set(v) for k, v in json.load(open(f'fac_{start}.json')).items()}
def legal(win):
    v = win[-M:]
    if v.startswith('^'): v = '^' + v.lstrip('^')
    return v in FAC[len(v)]
def feats(t):
    s = '^' * (m - 1) + t + '$'; c = collections.Counter()
    for i in range(len(t) + 1): c[(i % p, s[i:i+m])] += 1
    return c
wi = ('^' * (m - 1), 0); wnodes = {wi: 0}; worder = [wi]; wedges = []; wends = []
i = 0
while i < len(worder):
    a, n = worder[i]; i += 1
    for ch in '1.:':
        if not legal(a + ch): continue
        b = ((a + ch)[1:], (n + 1) % p)
        if b not in wnodes: wnodes[b] = len(worder); worder.append(b)
        wedges.append((wnodes[(a, n)], wnodes[b], (n % p, a + ch)))
    if legal(a + '$') and (a[-1] == '^' or a[-1] == '1'): wends.append((wnodes[(a, n)], (n % p, a + '$')))
steps = {}
seen = set()
for n in range(1, N + 1):
    for x in range(1 << (n - 1), 1 << n):
        t = bin(x)[2:][::-1].replace('0', '.')
        while t not in seen:
            seen.add(t); u = gcore.step(start, t)
            d = collections.Counter(feats(u)); d.subtract(feats(t))
            key = tuple(sorted((k, v) for k, v in d.items() if v))
            if key and key not in steps: steps[key] = (t, u)
            t = u
keys = list(steps)
def feasible(sel, Hmax=None):
    var = {}
    def vid(k):
        if k not in var: var[k] = len(var)
        return var[k]
    rows = []; cols = []; vals = []; rhs = []
    for key in sel:
        r = len(rhs)
        for k, v in key: rows.append(r); cols.append(vid(k)); vals.append(v)
        rhs.append(0)
    vid('H')
    for (a, b, win) in wedges:
        r = len(rhs); t = collections.Counter(); t[('g', b)] += 1; t[('g', a)] -= 1; t[win] -= 1
        for k, v in t.items():
            if v: rows.append(r); cols.append(vid(k)); vals.append(v)
        rhs.append(-1)
    for (a, win) in wends:
        r = len(rhs); t = collections.Counter(); t[('g', a)] -= 1; t[win] -= 1; t['H'] -= 1
        for k, v in t.items():
            if v: rows.append(r); cols.append(vid(k)); vals.append(v)
        rhs.append(0)
    nv = len(var); A = coo_matrix((vals, (rows, cols)), shape=(len(rhs), nv)).tocsr()
    ks = sorted(var, key=var.get)
    bounds = [(0, Hmax) if k == 'H' else ((0, 0) if k == ('g', 0) else ((None, None) if k[0] == 'g' else (-1000, 1000))) for k in ks]
    cost = np.array([1.0 if k == 'H' else 0.0 for k in ks])
    res = linprog(cost, A_ub=A, b_ub=np.array(rhs, float), bounds=bounds, method='highs')
    return res.status == 0
print(f"start {start} window {m} clock {p}, seeds to {N}, lower bound on Inv_{M}: {len(keys)} distinct steps; all feasible: {feasible(keys)}")
cur = keys
chunk = len(cur) // 2
while chunk >= 1:
    i = 0
    while i < len(cur):
        trial = cur[:i] + cur[i + chunk:]
        if trial and not feasible(trial): cur = trial
        else: i += chunk
    chunk //= 2
print("infeasible core:", len(cur), "steps")
for key in cur:
    t, u = steps[key]
    print(f"   {t}  ->  {u}     width {len(t)} -> {len(u)}")
