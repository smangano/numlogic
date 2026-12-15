"""Shortest positive-weight return to residue 0 at each width, by dynamic programming over walk length.
best[v] = largest weight of a walk of exactly t pairs from 0 to v.  Prints the first t with best[0] > 0
and one witness control word, replayed with graph.walk.
Run: python3 posret.py 2 18"""
import sys, numpy as np
from graph import walk
NEG = -10**6
def run(k, tmax=120):
    Q = 1 << k; L = np.arange(Q, dtype=np.int64)
    Tv = lambda x: np.where(x % 2 == 0, x // 2, (3 * x + 1) // 2)
    x = Tv(L); legal0 = ~((L % 2 == 1) & (3 * L + 1 >= 2 * Q))
    M0 = x % Q; M1 = (x + Q // 2) % Q
    s = [Tv(M0) % Q, Tv(M1) % Q]; w = [(L % 2) + (M0 % 2) - 1, (L % 2) + (M1 % 2) - 1]
    best = np.full(Q, NEG, dtype=np.int64); best[0] = 0; hist = [best]
    for t in range(1, tmax + 1):
        new = np.full(Q, NEG, dtype=np.int64)
        c0 = np.where(legal0 & (best > NEG), best + w[0], NEG); np.maximum.at(new, s[0], c0)
        c1 = np.where(best > NEG, best + w[1], NEG); np.maximum.at(new, s[1], c1)
        best = new; hist.append(best)
        if best[0] > 0:
            # walk back
            v = 0; word = ""
            for u in range(t, 0, -1):
                prev = hist[u - 1]; found = False
                for a in (1, 0):
                    cand = np.nonzero((s[a] == v) & (prev > NEG) & (prev + w[a] == hist[u][v]) & ((a == 1) | legal0))[0]
                    if len(cand): word = str(a) + word; v = int(cand[0]); found = True; break
                assert found
            assert v == 0
            end, wt, _ = walk(0, word, k); assert end == 0 and wt == int(best[0]) > 0
            return t, wt, word
    return None
for k in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
    r = run(k)
    print("k=%2d:" % k, "no positive return within 120 pairs" if r is None else "%d pairs, weight %+d, controls %s" % r)
