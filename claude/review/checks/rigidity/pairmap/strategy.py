"""Wider witness format for the pair question: lifts chosen WITHOUT looking ahead.

At lift depth j the join state is a j-tuple of bits s (one boundary bit per lift level).  s -w-> s' (w = u or v) iff there are
words w = W_0, W_1, ..., W_j with W_i a lift of W_{i-1} starting with parity s_i and with terminal bit s'_i.
COVERAGE PROPERTY TESTED: a nonempty set S of join states such that every s in S has a u-successor and a v-successor in S.
Then every concatenation over {u, v} has j successive lifts, chosen block by block with the boundary bits shared at each join
(the lift of a block may depend on the past through s, never on the future).  The one-vertex pair map of pairmap.py is the
special case where the lifted blocks do not depend on s.  If such S exists for every j, the pair passes every depth.
A pair can pass depth j (every concatenation has j lifts) and still have no such S: its lifts then depend on the future.
Usage: python3 strategy.py JMAX u v [u v ...]   or   python3 strategy.py JMAX all LMAX   or   python3 strategy.py JMAX equal LMAX   (last argument 'full' prints the whole top class)"""
import sys, itertools, functools
def ptag(t, d):
    a, b = t >> 1, t & 1; e = 0 if a == b else 1; p = 0 if e == d else 1
    return 2*p + (1 if e == 1 and (a == 1 or p == 1) else 0)
@functools.lru_cache(None)
def lifts(w, a, r):
    n = len(w); out = []
    def rec(i, par, acc):
        if i == n: out.append(tuple(acc)); return
        for b in (0, 1):
            for d in ((0, 1) if i < n-1 else (r,)):
                if ptag(2*par + b, d) == w[i]: rec(i+1, d, acc + [2*par + b])
    rec(0, a, []); return tuple(out)
def succs(s, w):
    R = {((), w)}
    for a in s:
        R = {(t + (r,), W2) for t, W in R for r in (0, 1) for W2 in lifts(W, a, r)}
        if not R: break
    return {t for t, _ in R}
def depth(u, v, JMAX):
    """largest j <= JMAX with a closed set S (0 if none at j = 1)"""
    best = 0
    for j in range(1, JMAX+1):
        S = set(itertools.product((0, 1), repeat=j)); E = {}
        for s in S: E[s] = (succs(s, u), succs(s, v))
        while True:
            bad = {s for s in S if not (E[s][0] & S) or not (E[s][1] & S)}
            if not bad: break
            S -= bad
        if not S: return best
        best = j
    return best
JMAX = int(sys.argv[1]); tw = lambda x: tuple(map(int, x))
if sys.argv[2] == 'all':
    LM = int(sys.argv[3]); W = [w for n in range(1, LM+1) for w in itertools.product(range(4), repeat=n)]
    P = [(u, v) for u in W for v in W if u[0] < v[0]]
elif sys.argv[2] == 'equal':     # all unordered pairs of distinct words of equal length (common prefixes allowed), Codex's reduced question
    LM = int(sys.argv[3]); P = [(u, v) for n in range(1, LM+1) for u, v in itertools.combinations(list(itertools.product(range(4), repeat=n)), 2)]
else:
    P = [(tw(sys.argv[i]), tw(sys.argv[i+1])) for i in range(2, len(sys.argv), 2)]
import collections; H = collections.Counter(); ex = {}
for u, v in P:
    d = depth(u, v, JMAX); H[d] += 1; ex.setdefault(d, []).append((''.join(map(str, u)), ''.join(map(str, v))))
print(f"pairs {len(P)}; largest depth j <= {JMAX} with a look-ahead-free strategy: histogram", sorted(H.items()))
if sys.argv[2] == "equal":
    cp = lambda u, v: next((i for i in range(len(u)) if u[i] != v[i]), len(u))
    print(" at the cap, by length and common prefix length:", sorted(collections.Counter((len(u), cp(u, v)) for u, v in ex.get(JMAX, [])).items()))
for d in sorted(ex)[-3:]: print(" depth", d, ("(cap reached)" if d == JMAX else ""), ex[d] if (d == JMAX and len(sys.argv) > 4 and sys.argv[-1] == "full") else ex[d][:30])
