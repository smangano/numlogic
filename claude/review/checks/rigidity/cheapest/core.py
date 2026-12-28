"""Shrink the cut graph of a word to a small subgraph that still has no proper colouring with C colours (greedy vertex deletion, SAT).
python3 core.py k word C seconds  ->  prints the kept cut indices (zero-based, cut i = after i labels) and the edges among them."""
import sys, time
from pysat.solvers import Cadical153
k = int(sys.argv[1]); word = sys.argv[2]; C = int(sys.argv[3]); T = float(sys.argv[4]); t0 = time.time()
L = open('filter_%d.txt' % k).read().split('\n'); n, dead = map(int, L[0].split()); Tb = [list(map(int, r.split())) for r in L[1:n+1]]
def run(q, s):
    for a in s:
        q = Tb[q][a]
        if q == dead: return dead
    return q
w = [int(c) for c in word]; N = len(w); P = [0]
for a in w: P.append(Tb[P[-1]][a])
E = [set() for _ in range(N + 1)]
for i in range(N + 1):
    for j in range(i + 1, N + 1):
        if run(P[i], w[j:]) == dead or run(P[j], w[i:]) == dead: E[i].add(j); E[j].add(i)
def colourable(V):
    V = sorted(V); S = set(V)
    # largest clique inside V, greedy, for symmetry breaking
    best = []
    def ext(R, Pm):
        if len(R) > len(best): best[:] = R
        for u in sorted(Pm, key=lambda u: -len(E[u] & Pm)):
            if len(R) + len(Pm) <= len(best): return
            ext(R + [u], Pm & E[u]); Pm = Pm - {u}
    ext([], set(S))
    if len(best) > C: return False
    idx = {v: i for i, v in enumerate(V)}; s = Cadical153(); var = lambda v, x: idx[v] * C + x + 1
    for x, u in enumerate(best): s.add_clause([var(u, x)])
    for v in V:
        s.add_clause([var(v, x) for x in range(C)])
        for u in E[v] & S:
            if u > v:
                for x in range(C): s.add_clause([-var(v, x), -var(u, x)])
    return s.solve()
V = set(range(N + 1)); assert not colourable(V)
# vertices of low degree first: a vertex with fewer than C neighbours inside V can always be removed
changed = True
while changed:
    changed = False
    for v in sorted(V):
        if len(E[v] & V) < C: V.discard(v); changed = True
print("after removing vertices of degree below", C, ":", len(V), "cuts", flush=True)
for v in sorted(V, key=lambda v: len(E[v] & V)):
    if time.time() - t0 > T: print("time limit: not minimal"); break
    if v in V and not colourable(V - {v}):
        V.discard(v)
        ch = True
        while ch:
            ch = False
            for u in sorted(V):
                if len(E[u] & V) < C: V.discard(u); ch = True
        print("  kept", len(V), flush=True)
V = sorted(V); print("cuts", V); print("edges among them", sum(len(E[v] & set(V)) for v in V) // 2, "of", len(V) * (len(V) - 1) // 2)
print("non-edges:", [(a, b) for i, a in enumerate(V) for b in V[i+1:] if b not in E[a]])
