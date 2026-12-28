"""Clique and chromatic number of the cut graph of one first-arrival word under the depth-k filter (filter_k.txt as for cheapest.cpp). Needs python-sat.
python3 chrom_word.py k word [word ...]"""
import sys
from pysat.solvers import Cadical153
k = int(sys.argv[1]); L = open('filter_%d.txt' % k).read().split('\n'); n, dead = map(int, L[0].split()); T = [list(map(int, r.split())) for r in L[1:n+1]]
def run(q, s):
    for a in s:
        q = T[q][a]
        if q == dead: return dead
    return q
for word in sys.argv[2:]:
    w = [int(c) for c in word]; N = len(w); P = [0]
    for a in w: P.append(T[P[-1]][a])
    assert dead not in P
    y = 0; rec = []; width = 0
    for i, a in enumerate(w):
        assert a // 2 == y % 2
        # 1494 step with control a % 2
        x, q, out, j = y, a % 2, 0, 0
        while x or q:
            d = 1494 // 6 ** (2 * q + x % 2) % 6; q, b = divmod(d, 2); out |= b << j; x >>= 1; j += 1
        y = out >> 1
        if y.bit_length() > width: width = y.bit_length(); rec.append(i + 1)
    gaps = [b - a for a, b in zip([0] + rec, rec)]
    E = [set() for _ in range(N + 1)]
    for i in range(N + 1):
        for j in range(i + 1, N + 1):
            if run(P[i], w[j:]) == dead or run(P[j], w[i:]) == dead: E[i].add(j); E[j].add(i)
    best = []
    def ext(R, Pm):
        global_best = best
        if len(R) > len(global_best): global_best[:] = R
        for u in sorted(Pm):
            if len(R) + len(Pm) <= len(global_best): return
            ext(R + [u], Pm & E[u]); Pm = Pm - {u}
    ext([], set(range(N + 1)))
    def col(c):
        s = Cadical153(); v = lambda i, x: i * c + x + 1
        for x, u in enumerate(best[:c]): s.add_clause([v(u, x)])   # symmetry breaking: fix the colours of a largest clique
        for i in range(N + 1):
            s.add_clause([v(i, x) for x in range(c)])
            for j in E[i]:
                if j > i:
                    for x in range(c): s.add_clause([-v(i, x), -v(j, x)])
        return s.solve()
    chi = next(c for c in range(int(__import__("os").environ.get("C0","10")), 40) if col(c))
    print("depth", k, "length", N, "ends at", y, "largest record gap", max(gaps), "edges", sum(map(len, E)) // 2, "clique", len(best), "chromatic number", chi, flush=True)
