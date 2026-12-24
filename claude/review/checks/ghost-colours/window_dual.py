# Farkas-style reading of the obstruction: minimise a shared slack s with E(u) - E(t) <= s on the core steps, exact lower bound.
import sys, collections, json, numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
import gcore
start, m, p, M = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
core = [l.split()[0] for l in open(sys.argv[5]) if l.strip()]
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
var = {}
def vid(k):
    if k not in var: var[k] = len(var)
    return var[k]
rows = []; cols = []; vals = []; rhs = []; tags = []
for t in core:
    u = gcore.step(start, t)
    d = collections.Counter(feats(u)); d.subtract(feats(t)); d['s'] = -1
    r = len(rhs)
    for k, v in d.items():
        if v: rows.append(r); cols.append(vid(k)); vals.append(v)
    rhs.append(0); tags.append(('step', t, u))
vid('H')
for (a, b, win) in wedges:
    r = len(rhs); t = collections.Counter(); t[('g', b)] += 1; t[('g', a)] -= 1; t[win] -= 1
    for k, v in t.items():
        if v: rows.append(r); cols.append(vid(k)); vals.append(v)
    rhs.append(-1); tags.append(('edge', worder[a], worder[b], win))
for (a, win) in wends:
    r = len(rhs); t = collections.Counter(); t[('g', a)] -= 1; t[win] -= 1; t['H'] -= 1
    for k, v in t.items():
        if v: rows.append(r); cols.append(vid(k)); vals.append(v)
    rhs.append(0); tags.append(('end', worder[a], win))
nv = len(var); A = coo_matrix((vals, (rows, cols)), shape=(len(rhs), nv)).tocsr()
ks = sorted(var, key=var.get)
Hmax = float(sys.argv[6]) if len(sys.argv) > 6 else 8
bounds = [(0, Hmax) if k == 'H' else ((0, None) if k == 's' else ((0, 0) if k == ('g', 0) else ((None, None) if k[0] == 'g' else (None, None)))) for k in ks]
cost = np.array([1.0 if k == 's' else 0.0 for k in ks])
res = linprog(cost, A_ub=A, b_ub=np.array(rhs, float), bounds=bounds, method='highs')
print(res.message.split('\n')[0], 'least shared rise s =', res.x[var['s']] if res.status == 0 else None)
lam = -res.ineqlin.marginals
print("multipliers on steps (scaled):")
mn = min(l for l, tg in zip(lam, tags) if tg[0] == 'step' and l > 1e-9)
tot = collections.Counter(); wsum = 0
for l, tg in zip(lam, tags):
    if tg[0] == 'step' and l > 1e-9:
        print("  %6.3f  %s -> %s   (width %d -> %d)" % (l / mn, tg[1], tg[2], len(tg[1]), len(tg[2])))
        d = collections.Counter(feats(tg[2])); d.subtract(feats(tg[1]))
        for k, v in d.items(): tot[k] += v * l / mn
        wsum += (len(tg[2]) - len(tg[1])) * l / mn
print("net width change of the combination: %.3f" % wsum)
print("net window counts of the combination (should be closed walks of the window automaton):")
for k, v in sorted(tot.items()):
    if abs(v) > 1e-7: print("   %+.3f  clock %d  %s" % (v, k[0], k[1]))
print("lower-bound edges used:")
for l, tg in zip(lam, tags):
    if tg[0] != 'step' and l > 1e-9: print("  %6.3f" % (l / mn), tg)
