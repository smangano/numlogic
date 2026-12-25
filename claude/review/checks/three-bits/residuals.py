#!/usr/bin/env python3
"""Is the set of complete columns of a scanner a regular language?  (my own check; evidence, not a proof)

A complete column of width n is the list of states entering the first unread bit at ticks 0..n-1 for some input
below 2^n (Lean: start CODE x n).  If the set L of all complete columns were accepted by a finite automaton with m
states, then for every n and d
  the number of different sets  { p : |p| = d, p s in L }  over endings s of length n - d   (pasts of an ending)
  the number of different sets  { s : |s| = d, p s in L }  over beginnings p of length n - d (futures of a beginning)
would both be at most m (2^m for the direction read against the automaton).  The script prints both counts.
usage: python3 -B residuals.py [CODE] [NMAX] [DMAX]      defaults 1494 26 10
"""
import sys
CODE = int(sys.argv[1]) if len(sys.argv) > 1 else 1494
NMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 26
DMAX = int(sys.argv[3]) if len(sys.argv) > 3 else 10
ROW = [[CODE // 6 ** (2 * q + b) % 6 for b in range(2)] for q in range(3)]
def extend(w, b):
    c, out = b, []
    for s in w:
        r = ROW[s][c]; out.append(r >> 1); c = r & 1
    out.append(ROW[0][c] >> 1)
    return tuple(out)
cols = {()}
print("width  columns | different sets of pasts of length d = 1..%d | different sets of futures of length d = 1..%d" % (DMAX, DMAX))
for n in range(1, NMAX + 1):
    cols = {extend(w, b) for w in cols for b in (0, 1)}
    if n < 12 and n != NMAX: continue
    pasts, futures = [], []
    for d in range(1, min(DMAX, n - 1) + 1):
        P, F = {}, {}
        for w in cols:
            P.setdefault(w[d:], set()).add(w[:d]); F.setdefault(w[:n - d], set()).add(w[n - d:])
        pasts.append(len({frozenset(v) for v in P.values()})); futures.append(len({frozenset(v) for v in F.values()}))
    print("%5d %8d | %s | %s" % (n, len(cols), " ".join(map(str, pasts)), " ".join(map(str, futures))), flush=True)
