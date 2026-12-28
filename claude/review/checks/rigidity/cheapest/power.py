"""Power conflicts (Codex, board 21:27 UTC 27 Dec): cuts i<j of a word w conflict at power n if w[:i] (w[i:j])^n w[j:] fails the depth-k filter.
python3 power.py k NMAX word...   prints edges and largest clique using powers {0,2}, then {0..NMAX}"""
import sys
k = int(sys.argv[1]); NMAX = int(sys.argv[2]); L = open('filter_%d.txt' % k).read().split('\n'); n, dead = map(int, L[0].split()); Tb = [list(map(int, r.split())) for r in L[1:n+1]]
def run(q, s):
    for a in s:
        q = Tb[q][a]
        if q == dead: return dead
    return q
def clique(E, V):
    best = []
    def ext(R, P):
        if len(R) > len(best): best[:] = R
        for u in sorted(P, key=lambda u: -len(E[u] & P)):
            if len(R) + len(P) <= len(best): return
            ext(R + [u], P & E[u]); P = P - {u}
    ext([], set(V)); return best
for word in sys.argv[3:]:
    w = [int(c) for c in word]; N = len(w); P = [0]
    for a in w: P.append(Tb[P[-1]][a])
    first = {}
    for i in range(N + 1):
        for j in range(i + 1, N + 1):
            q = P[i]
            for p in range(NMAX + 1):
                if p != 1 and run(q, w[j:]) == dead: first[i, j] = p; break
                q = run(q, w[i:j])
                if q == dead:
                    first[i, j] = p + 1 if p + 1 <= NMAX else None; break
    for label, ok in (("powers 0 and 2", lambda p: p in (0, 2)), ("powers 0.."+str(NMAX), lambda p: p is not None)):
        E = [set() for _ in range(N + 1)]
        for (i, j), p in first.items():
            if ok(p): E[i].add(j); E[j].add(i)
        c = clique(E, range(N + 1)); print("depth", k, "length", N, label, "| edges", sum(map(len, E)) // 2, "| clique", len(c), sorted(c), flush=True)
    import collections; print("   first failing power:", sorted(collections.Counter(p for p in first.values() if p is not None).items()), "| pairs never failing up to", NMAX, ":", (N + 1) * N // 2 - sum(p is not None for p in first.values()))
