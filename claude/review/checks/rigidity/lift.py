"""Independent check of Codex's five-word example (PR 107, 11:09 UTC), from the base-six table of 1494.
Width n, ceiling c. A low word L (n bits) and L' conflict if some high word H has L + 2^n H reached from a seed
below 2^n and L' + 2^n H eventually passing c bits (or the reverse). Lifted conflict from (n, c) to (n+1, c'):
conflict at width n, or for some appended bit b the words L + 2^n b and L' + 2^n b conflict at width n+1."""
import sys, itertools
CODE = 1494
def F(x):
    out = q = i = 0
    while x or q:
        e = CODE // 6 ** (2 * q + (x & 1)) % 6
        out |= (e & 1) << i; i += 1; q = e >> 1; x >>= 1
    return out >> 1
def reached(n):
    R = set()
    for s in range(1 << n):
        x = s
        while x not in R:
            R.add(x); x = F(x)
    return R
_bad = {}
def bad(x, c):  # does the orbit of x ever reach a value of more than c bits?
    k = (x, c)
    if k in _bad: return _bad[k]
    seen = []; s = set(); y = x; r = False
    while y not in s:
        if y.bit_length() > c: r = True; break
        s.add(y); seen.append(y); y = F(y)
    for z in seen: _bad[(z, c)] = r
    return r
def conflicts(n, c):
    R = reached(n); assert max(R).bit_length() <= c, "ceiling not safe"
    hs = {}
    for x in R: hs.setdefault(x >> n, set()).add(x & ((1 << n) - 1))
    E = set()
    for H, Ls in hs.items():
        B = [l for l in range(1 << n) if bad(l + (H << n), c)]
        for a in Ls:
            for b in B:
                if a != b: E.add((min(a, b), max(a, b)))
    return E
def lifted(n, c, c2):
    E = set(conflicts(n, c)); E2 = conflicts(n + 1, c2)
    for a, b in itertools.combinations(range(1 << n), 2):
        for bit in (0, 1):
            if (a + (bit << n), b + (bit << n)) in E2: E.add((a, b))
    return E
def maxclique(V, E):
    adj = {v: set() for v in V}
    for a, b in E: adj[a].add(b); adj[b].add(a)
    best = []
    def bk(Rr, P, X):
        nonlocal best
        if not P and not X:
            if len(Rr) > len(best): best = Rr[:]
            return
        if len(Rr) + len(P) <= len(best): return
        u = max(P | X, key=lambda v: len(adj[v] & P))
        for v in list(P - adj[u]):
            bk(Rr + [v], P & adj[v], X & adj[v]); P = P - {v}; X = X | {v}
    bk([], set(V), set())
    return sorted(best)
M = {}
for n in range(1, 9): M[n] = max(reached(n)).bit_length()
print("widest values M(n):", M)
W = [0, 15, 18, 24, 31]
for n, c, c2 in [(5, 7, 9), (5, 9, 9), (5, 10, 10), (5, 11, 11), (5, 11, 13), (5, 13, 13), (6, 9, 14), (6, 14, 14), (7, 14, 14), (4, 6, 7), (4, 7, 7)]:
    try:
        E0 = conflicts(n, c); E = lifted(n, c, c2)
    except AssertionError as e:
        print(n, c, c2, e); continue
    V = range(1 << n)
    q0 = maxclique(V, E0); q = maxclique(V, E)
    five = all((a, b) in E for a, b in itertools.combinations(W, 2)) if n == 5 else None
    print(f"n {n} ceilings {c}->{c2}: width-n clique {len(q0)}, lifted clique {len(q)} {q}" + (f", Codex's five words pairwise lifted-conflicting: {five}" if five is not None else ""))
