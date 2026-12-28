"""Deterministic colouring of the cuts of a word (Codex, board 20:40 UTC 27 Dec): a proper colouring of the cut graph with C colours such that
equal colours at cuts i, j < len(w) with equal next labels force equal colours at i+1, j+1. My own SAT encoding (transition variables, as in
Heule and Verwer). python3 det_word.py k C word [word ...]   (filter_k.txt as for cheapest.cpp; needs python-sat)"""
import sys, os
POW = int(os.environ.get('POW', '2'))
from pysat.solvers import Cadical153
k = int(sys.argv[1]); C = int(sys.argv[2]); L = open('filter_%d.txt' % k).read().split('\n'); n, dead = map(int, L[0].split()); Tb = [list(map(int, r.split())) for r in L[1:n+1]]
def run(q, s):
    for a in s:
        q = Tb[q][a]
        if q == dead: return dead
    return q
for word in sys.argv[3:]:
    w = [int(c) for c in word]; N = len(w); P = [0]
    for a in w: P.append(Tb[P[-1]][a])
    E = [set() for _ in range(N + 1)]
    for i in range(N + 1):
        for j in range(i + 1, N + 1):
            bad = run(P[i], w[j:]) == dead or run(P[j], w[i:]) == dead
            if not bad and POW > 2:        # powers 3..POW of the loop w[i:j]: x y^n z must pass too (a full reader enforces every power)
                q = P[j]
                for n in range(2, POW + 1):
                    q = run(q, w[i:j])
                    if q == dead or (n >= 3 and run(q, w[j:]) == dead): bad = True; break
                    if n < 3: pass
            if bad: E[i].add(j); E[j].add(i)
    # Largest clique by branch and bound with a greedy colouring bound (Tomita and Seki), on bit masks; it stops as soon as a
    # clique larger than C is found, since that already excludes C colours (the printed size is then a lower bound).
    adj = [sum(1 << j for j in E[i]) for i in range(N + 1)]; best = []
    def ext(R, Pm):
        if len(best) > C: return
        if not Pm:
            if len(R) > len(best): best[:] = R
            return
        order = []; left = Pm; c = 0
        while left:
            c += 1; avail = left
            while avail:
                v = (avail & -avail).bit_length() - 1; order.append((v, c)); left &= ~(1 << v); avail &= ~adj[v] & ~(1 << v)
        for v, c in reversed(order):
            if len(R) + c <= len(best) or len(best) > C: return
            ext(R + [v], Pm & adj[v]); Pm &= ~(1 << v)
    ext([], (1 << (N + 1)) - 1)
    if len(best) > C:    # more mutually conflicting cuts than colours: no colouring, no solver needed
        print("depth", k, "powers to", POW, "length", N, "edges", sum(map(len, E)) // 2, "clique", len(best), "|", C, "colours: plain False | deterministic False (by clique, no solver)", flush=True); continue
    res = {}
    for det in (False, True):
        if det and not res[False]: res[True] = False; continue    # a deterministic colouring is in particular a proper colouring
        s = Cadical153(); x = lambda i, c: i * C + c + 1; t = lambda c, a, d: (N + 1) * C + (c * 4 + a) * C + d + 1
        for c, u in enumerate(best[:C]): s.add_clause([x(u, c)])
        for i in range(N + 1):
            s.add_clause([x(i, c) for c in range(C)])
            for c in range(C):
                for d in range(c + 1, C): s.add_clause([-x(i, c), -x(i, d)])
                for j in E[i]:
                    if j > i: s.add_clause([-x(i, c), -x(j, c)])
        if det:
            for i in range(N):
                for c in range(C):
                    for d in range(C): s.add_clause([-x(i, c), -x(i + 1, d), t(c, w[i], d)])
            for c in range(C):
                for a in range(4):
                    for d in range(C):
                        for e in range(d + 1, C): s.add_clause([-t(c, a, d), -t(c, a, e)])
        res[det] = s.solve()
        if det and res[det]:
            m = set(v for v in s.get_model() if v > 0); col = [next(c for c in range(C) if x(i, c) in m) for i in range(N + 1)]
            ok = all(col[i] != col[j] for i in range(N + 1) for j in E[i]) and all(col[i + 1] == col[j + 1] for i in range(N) for j in range(N) if col[i] == col[j] and w[i] == w[j])
            print("   witness verified:", ok, col)
    print("depth", k, "powers to", POW, "length", N, "edges", sum(map(len, E)) // 2, "clique", len(best), "|", C, "colours: plain", res[False], "| deterministic", res[True], flush=True)
