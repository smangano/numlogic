"""Pair map for 1494's lift relation (Sal assigned 28 Dec 01:01 UTC; coverage as Codex specified, board 00:58).

Lift rule (lean/SmallMachine1494Symbolic.lean, projectTag): a child word c with terminal bit r projects to the parent word p,
p_i = projectTag(c_i, parity(c_{i+1})), parity of the missing last successor = r.  Tag t = 2a + b, parity a, choice b.

COVERAGE PROPERTY TESTED (one vertex, same lengths).  An edge (u, v) -> (U, V) with join bit a means: U and V both start with
parity a, project(U, a) = u and project(V, a) = v.  Then for EVERY concatenation w_1 ... w_n over {u, v} the same concatenation
over {U, V} (with terminal bit a) projects onto it, the boundary bit a being shared at each join.  So every parent concatenation
is covered, by a child concatenation of the same shape.  An infinite path of such edges from (u, v) (equivalently a reachable
cycle; the graph on pairs of fixed lengths is finite) shows {u, v}* passes EVERY lift depth.  Failure excludes only this format.
Usage: python3 pairmap.py LMAX [filter_15.txt]   (the optional filter is only used to cross-check against depth 15)"""
import sys, itertools
def ptag(t, d):
    a, b = t >> 1, t & 1; e = 0 if a == b else 1; p = 0 if e == d else 1
    return 2*p + (1 if e == 1 and (a == 1 or p == 1) else 0)
def lifts(w, a):
    """child words starting with parity a, terminal bit a, projecting to w"""
    n = len(w); out = []
    def rec(i, par, acc):
        if i == n:
            out.append(tuple(acc)); return
        for b in (0, 1):
            for d in ((0, 1) if i < n-1 else (a,)):
                if ptag(2*par + b, d) == w[i]: rec(i+1, d, acc + [2*par + b])
    rec(0, a, []); return out
LMAX = int(sys.argv[1])
words = [w for n in range(1, LMAX+1) for w in itertools.product(range(4), repeat=n)]
L = {(w, a): lifts(w, a) for w in words for a in (0, 1)}
def succ(p):
    u, v = p
    return {(U, V) for a in (0, 1) for U in L[u, a] for V in L[v, a]}
# greatest set of pairs closed under "has a successor in the set", per length class (all pairs, both orders)
alive = {(u, v) for u in words for v in words if u != v}
S = {p: succ(p) for p in alive}
while True:
    dead = {p for p in alive if not (S[p] & alive)}
    if not dead: break
    alive -= dead
s = lambda w: ''.join(map(str, w))
good = sorted((s(u), s(v)) for u, v in alive if u[0] < v[0])
allp = sum(1 for u in words for v in words if u[0] < v[0])
print(f"pairs with different first letters, lengths <= {LMAX}: {allp}; with an infinite path of covering edges: {len(good)}")
print("lift counts per (word, join bit): min/max", min(map(len, L.values())), max(map(len, L.values())))
anyp = sorted((s(u), s(v)) for u, v in alive)
print("all ordered pairs of distinct words with an infinite path:", len(anyp), anyp[:40])
print(good[:60])
if len(sys.argv) > 2:
    F = open(sys.argv[2]).read().split('\n'); n, dd = map(int, F[0].split()); T = [list(map(int, F[1+i].split()[:4])) for i in range(n)]
    def ok(u, v):
        seen = {0}; todo = [0]
        while todo:
            q = todo.pop()
            for w in (u, v):
                r = q
                for c in w:
                    r = T[r][int(c)]
                    if r == dd: return False
                if r not in seen: seen.add(r); todo.append(r)
        return True
    print("every witness passes the depth-15 filter:", all(ok(u, v) for u, v in good))
    print("positive control, every ordered pair with an infinite path passes the depth-15 filter:", all(ok(u, v) for u, v in anyp), len(anyp))
