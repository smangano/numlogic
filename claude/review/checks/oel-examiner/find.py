"""Which public tables can a deliberately simple price rule settle? One tick, reader <= 3 states, final fees with fee(t) <= pay(t,0)+fee(t0)."""
import json, sys, time
from itertools import product
from multiprocessing import Pool
import numpy as np
from scipy.optimize import linprog
T = json.load(open('/home/user/numlogic/orbit-evolution-lab/examples/d2/d222/tasks.json')); T = T.get('tasks', T) if isinstance(T, dict) else T
codes = [t if isinstance(t, int) else t.get('code', t.get('id')) for t in T]
def readers():
    out = []
    for n in (1, 2, 3):
        for d in product(range(n), repeat=2*n):
            seen = [0]
            for s in seen:
                for b in (0, 1):
                    if d[2*s+b] not in seen: seen.append(d[2*s+b])
            if seen == list(range(n)): out.append(d)
    return out
def run(job):
    c, d = job; R = [((c//6**i % 6)//2, (c//6**i % 6) % 2) for i in range(6)]; n = len(d)
    idx = {}; todo = []
    def node(k):
        if k not in idx: idx[k] = len(idx); todo.append(k)
        return n+n//2+idx[k]
    m = n//2; rows = [({n+i: 1, 2*i: -1} if d[2*i] == i else {n+i: 1, 2*i: -1, n+d[2*i]: -1}, 0) for i in range(m)]
    rows = [r if d[2*i] != i else ({2*i: -1}, 0) for i, r in enumerate(rows)]                     # list of (dict, rhs): sum <= rhs
    for b in (0, 1): rows.append(({node((R[b][0], d[b], 0)): 1, b: -1}, 0))
    while todo:
        q, a, t = todo.pop(); k = n+n//2+idx[q, a, t]
        o0, o1 = R[2*q][1], R[2*R[2*q][0]][1]; e = {k: -1}
        e[n+a] = e.get(n+a, 0)-1; f = t
        for z in ([o0, 1] if o1 else [1] if o0 else []): e[2*f+z] = e.get(2*f+z, 0)+1; f = d[2*f+z]
        e[n+f] = e.get(n+f, 0)+1
        rows.append((e, 0))
        for b in (0, 1):
            q2, o = R[2*q+b]; s = node((q2, d[2*a+b], d[2*t+o])); e = {}
            for i, v in ((s, 1), (2*t+o, 1), (k, -1), (2*a+b, -1)): e[i] = e.get(i, 0)+v
            rows.append((e, 0))
    N = n+n//2+len(idx); A = np.zeros((len(rows), N))
    for i, (e, _) in enumerate(rows):
        for j, v in e.items(): A[i, j] = v
    s = linprog([1]*(n+m)+[0]*(N-n-m), A_ub=A, b_ub=np.zeros(len(rows)), bounds=[(1, None)]*n+[(0, None)]*m+[(None, None)]*(N-n-m), method='highs')
    return c, d, (None if s.x is None else [round(float(v), 4) for v in s.x]), list(idx)
if __name__ == '__main__':
    rs = readers(); print(len(rs), "readers", len(codes), "tables"); done = {}
    with Pool(3) as p:
        for c, d, x, ids in p.imap(run, [(c, d) for d in rs for c in codes], 64):
            if x and c not in done: done[c] = (d, x, ids); print(c, d, x, flush=True)
    json.dump({str(c): v for c, v in done.items()}, open('found.json', 'w'))
