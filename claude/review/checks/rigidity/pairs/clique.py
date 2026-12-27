"""Largest set of k-bit prefixes that are pairwise forced apart, from relax output (status 1 = the closure passed the cap)."""
import sys
def best(V, adj):
    r = []
    def bk(R, P, X):
        nonlocal r
        if not P and not X:
            if len(R) > len(r): r = R[:]
            return
        if len(R) + len(P) <= len(r): return
        u = max(P | X, key=lambda v: len(adj[v] & P))
        for v in list(P - adj[u]): bk(R + [v], P & adj[v], X & adj[v]); P = P - {v}; X = X | {v}
    bk([], set(V), set()); return sorted(r)
for f in sys.argv[1:]:
    adj = {}
    for l in open(f):
        a, b, s, *_ = map(int, l.split()); adj.setdefault(a, set()); adj.setdefault(b, set())
        if s == 1: adj[a].add(b); adj[b].add(a)
    c = best(adj, adj); print(f, "states forced:", len(c), c)
