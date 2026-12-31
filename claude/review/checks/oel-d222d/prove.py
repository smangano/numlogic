"""D2.22d review: try to PROVE P(F^8 x) <= max(P(x), ..., P(F^7 x)) on 13820 for fixed charges.
Sufficient condition: fixed weights l_i >= 0, sum 1, with P(F^8 x) <= sum l_i P(F^i x) for every x. That is one linear
program over the product of 8 scanner copies and 9 readers (floating point here).
Outcome: more than 400,000 product nodes for every reader, so this attempt decided nothing.
On 13820 every scanner state copies a one, so at the top digit of x all rows emit a one and every earlier digit counts."""
import sys, time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
code = 13820; M = 8
R = [((code//6**i % 6)//2, (code//6**i % 6) % 2) for i in range(6)]
assert all(R[2*q+1][1] == 1 for q in range(3))
def tick(x):
    q = y = 0
    for j in range(x.bit_length()+2): q, o = R[2*q + (x >> j & 1)]; y |= o << j
    return y >> 1
def setup(dst, w):
    pay, fee = w[:6], w[6:]
    def price(x):
        a = s = 0
        while x: i = 2*a+(x & 1); s += pay[i]; a = dst[i]; x >>= 1
        return s+fee[a]
    def column(node, b, j):      # j = column index; row i (1..M) feeds digit j-i of x_i
        q, a = list(node[0]), list(node[1]); c = [0]*(M+1)
        for i in range(M+1):
            if j >= i: k = 2*a[i]+b; c[i] = pay[k]; a[i] = dst[k]
            if i < M: k = 2*q[i]+b; q[i], b = R[k]
        return (tuple(q), tuple(a)), c
    return price, column
def build(dst, w):
    price, column = setup(dst, w); fee = w[6:]; pay = w[:6]
    # start-up: rows i > j have not started; scanner i starts at column i (its input is x_i digit 0)
    roots = {}; 
    for p in range(1 << M):
        q = [0]*M; a = [0]*(M+1); c = [0]*(M+1)
        for j in range(M):
            b = p >> j & 1
            for i in range(M+1):
                if j < i: break
                k = 2*a[i]+b; c[i] += pay[k]; a[i] = dst[k]
                if i < M: q[i], b = R[2*q[i]+b]
        roots.setdefault((tuple(q), tuple(a)), set()).add(tuple(c))
    idx = {n: k for k, n in enumerate(roots)}; nodes = list(roots); edges = []; fin = []
    for n in nodes:
        for b in (0, 1):
            m, c = column(n, b, M)
            if m not in idx: idx[m] = len(nodes); nodes.append(m)
            edges.append((idx[n], idx[m], [c[M]-c[i] for i in range(M)]))
            if b:                       # b was the top digit: feed zeros, charge up to the last one of each row
                q, a = list(m[0]), list(m[1]); tot = list(c); best = [t+fee[s] for t, s in zip(tot, a)]
                for _ in range(3*M+6):
                    d = 0
                    for i in range(M+1):
                        k = 2*a[i]+d; tot[i] += pay[k]; a[i] = dst[k]
                        if d: best[i] = tot[i]+fee[a[i]]
                        if i < M: q[i], d = R[2*q[i]+d]
                fin.append((idx[n], [best[M]-best[i] for i in range(M)]))
        if len(nodes) > 400000: return None
    return price, roots, idx, nodes, edges, fin
def solve(dst, w):
    t = time.time(); g = build(dst, w)
    if g is None: print(dst, w, "too many nodes"); return
    price, roots, idx, nodes, edges, fin = g; N = len(nodes)
    r, c, v, ub = [], [], [], []; row = 0
    def put(src, tgt, e, const=0):
        nonlocal row
        for i, z in enumerate(e):
            if z: r.append(row); c.append(i); v.append(z)
        if src is not None: r.append(row); c.append(M+src); v.append(-1)
        if tgt is not None: r.append(row); c.append(M+tgt); v.append(1)
        r.append(row); c.append(M+N); v.append(-1 if src is None else 0); ub.append(0); row += 1
    for a, b, e in edges: put(a, b, e)
    for a, e in fin: put(a, None, e)
    for n, cs in roots.items():
        for q in cs: put(None, idx[n], [q[M]-q[i] for i in range(M)])
    A = csr_matrix((v, (r, c)), shape=(row, M+N+1))
    eq = csr_matrix(([1]*M, ([0]*M, range(M))), shape=(1, M+N+1)); obj = np.zeros(M+N+1); obj[-1] = 1
    s = linprog(obj, A_ub=A, b_ub=ub, A_eq=eq, b_eq=[1], bounds=[(0, 1)]*M+[(None, None)]*N+[(0, None)], method="highs", options={"time_limit": 200})
    print(dst, w, "nodes", N, "edges", len(edges), s.message[:60], "excess", None if s.x is None else round(s.x[-1], 4), "weights", None if s.x is None else np.round(s.x[:M], 3), f"{time.time()-t:.0f}s", flush=True)
if __name__ == "__main__":
    solve((1,1,0,2,1,0), (22,1,17,1,20,1,4,0,2))
    solve((1,1,1,2,1,0), (13,1,6,1,11,1,2,7,0))
    solve((1,1,2,2,1,0), (89,2,77,2,85,2,14,0,16))
