"""Closed deterministic colouring of a word (review of Codex's infinite-path criterion, 28 Dec 00:10 UTC).
Colours c(0..N) with the successor rule define a graph G on colours (edges = observed (colour, label, colour)). A full reader's states along one
occurrence satisfy more than the single-splice test: EVERY path of G from c(0) spells a word the reader accepts, so it must pass the depth-k filter
(single splices, powers and all multiple splices are special cases). Encoding: R(c, s) = "colour c can be reached together with filter state s".
python3 closed_word.py k C word      (filter_k.txt in the current directory; needs python-sat)"""
import sys
from pysat.solvers import Cadical153
k = int(sys.argv[1]); C = int(sys.argv[2]); L = open('filter_%d.txt' % k).read().split('\n'); n, dead = map(int, L[0].split()); Tb = [list(map(int, r.split())) for r in L[1:n+1]]
word = sys.argv[3]; w = [int(c) for c in word]; N = len(w); P = [0]
for a in w: P.append(Tb[P[-1]][a])
assert dead not in P
x = lambda i, c: i * C + c + 1
t = lambda c, a, d: (N + 1) * C + (c * 4 + a) * C + d + 1
base = (N + 1) * C + 4 * C * C
R = lambda c, s: base + c * n + s + 1
for closed in (False, True):
    s = Cadical153()
    s.add_clause([x(0, 0)])
    for i in range(N + 1):
        s.add_clause([x(i, c) for c in range(C)])
        for c in range(C):
            for d in range(c + 1, C): s.add_clause([-x(i, c), -x(i, d)])
    for i in range(N):
        for c in range(C):
            for d in range(C): s.add_clause([-x(i, c), -x(i + 1, d), t(c, w[i], d)])
    for c in range(C):
        for a in range(4):
            for d in range(C):
                for e in range(d + 1, C): s.add_clause([-t(c, a, d), -t(c, a, e)])
    for i in range(N + 1):
        for c in range(C): s.add_clause([-x(i, c), R(c, P[i])])
    if closed:
        for c in range(C):
            for q in range(n):
                if q == dead: continue
                for a in range(4):
                    z = Tb[q][a]
                    for d in range(C):
                        s.add_clause([-R(c, q), -t(c, a, d)] + ([R(d, z)] if z != dead else []))
    else:   # single-splice test only: same colour at i, j => suffix from j readable from P[i] (and the reverse)
        def run(q, u):
            for a in u:
                q = Tb[q][a]
                if q == dead: return dead
            return q
        for i in range(N + 1):
            for j in range(i + 1, N + 1):
                if run(P[i], w[j:]) == dead or run(P[j], w[i:]) == dead:
                    for c in range(C): s.add_clause([-x(i, c), -x(j, c)])
    ok = s.solve()
    print("depth", k, "length", N, C, "colours |", "closed (all paths of the colour graph)" if closed else "single splices + successors", ":", ok, flush=True)
