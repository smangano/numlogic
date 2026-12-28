"""1494, the nine period-45 cycles from the census: how are they related?
Column picture: rows t = 0..44 (ticks), cell j from the low end. Reading upward the pair (state vector before cell j, column j) determines
everything above it, so two cycles that agree on one such pair (after a rotation of the ticks) share their whole top.
 (1) for every pair of cycles: the largest number of top columns on which all 45 rows agree, over rotations;
 (2) for every cycle: the levels j at which all 45 scan states are 0. There the part above j is by itself a cycle of period dividing 45.
"""
import sys
from verify45 import F, NX, EM, rebuild
P = 45
pts = [l.split() for l in open(sys.argv[1]) if l.strip()]; C = []
for rows, w in pts:
    for flip in (False, True):
        xs = rebuild(int(w, 16), P, flip)
        if xs and F(xs[0]) == xs[1] : break
    assert all(F(xs[t]) == xs[(t + 1) % P] for t in range(P)); C.append(xs)
def states(xs):
    # S[j][t] = state of the scan of x_t before cell j
    W = max(x.bit_length() for x in xs) + 3; S = [[0] * P]
    for j in range(W): S.append([NX[S[j][t]][(xs[t] >> j) & 1] for t in range(P)])
    return S
def node_seq(xs):
    S = states(xs); W = len(S) - 1
    return [(tuple(S[j]), tuple((xs[t] >> j) & 1 for t in range(P))) for j in range(W)]
N = [node_seq(xs) for xs in C]
def rotn(n, g): return (n[0][g:] + n[0][:g], n[1][g:] + n[1][:g])
print("(1) shared top, in columns (cells), best rotation; diagonal = width of the widest row")
for a in range(len(C)):
    row = []
    for b in range(len(C)):
        if a == b: row.append(max(x.bit_length() for x in C[a])); continue
        best = 0; idx = {n: j for j, n in enumerate(N[b])}
        for g in range(P):
            for j, n in enumerate(N[a]):
                r = rotn(n, g)
                if r in idx and any(r[1]) :
                    best = max(best, len(N[a]) - 3 - j); break
        row.append(best)
    print("  cycle %d:" % (a + 1), " ".join("%4d" % v for v in row))
print("(2) levels where all 45 states are 0 (above the bottom), and what sits above them")
known = {min(xs): k + 1 for k, xs in enumerate(C)}
for k, xs in enumerate(C):
    S = states(xs); out = []
    for j in range(1, max(x.bit_length() for x in xs)):
        if not any(S[j]):
            ys = [x >> j for x in xs]; ok = all(F(ys[t]) == ys[(t + 1) % P] for t in range(P))
            per = next(g for g in range(1, P + 1) if P % g == 0 and all(ys[t] == ys[(t + g) % P] for t in range(P)))
            out.append((j, max(y.bit_length() for y in ys), per, ok, known.get(min(ys), "-")))
    print("  cycle %d: %s" % (k + 1, out if out else "none"))
