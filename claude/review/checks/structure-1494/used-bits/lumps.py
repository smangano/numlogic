#!/usr/bin/env python3
"""Exact share of n-bit inputs with excursion >= h (merged search, every input below 2^50) against the share for a
row that never runs out of fresh bits (fuel_excursion.log).   python3 lumps.py
Prints log2 of the ratio real/refuelled, the largest ratio over widths for each h, and the widths where it occurs."""
import re, math, os
here = os.path.dirname(os.path.abspath(__file__))
P = {}
for line in open(os.path.join(here, "fuel_excursion.log")):
    if line.startswith("#"): N = int(line.split("rows=")[1].split()[0]); continue
    h, c = map(int, line.split()); P[h] = (c / N, c)
D = {}
for line in open(os.path.join(here, "..", "..", "merged-search", "results-1494-50.txt")):
    m = re.match(r"1494 n=\s*(\d+).*counts by height: ([\d ]+?)\s+classes by height", line)
    c = list(map(int, m.group(2).split())); D[int(m.group(1))] = c
def share(n, h):
    c = D[n]; return sum(c[h:]) / 2 ** (n - 1) if h < len(c) else 0.0
hs = [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30]
print("log2( exact share at width n / share with unlimited fresh bits );  '.' = no input of that width climbs so far")
print("  n " + " ".join("%6d" % h for h in hs))
for n in range(24, 51):
    print("%3d " % n + " ".join(("%6.2f" % math.log2(share(n, h) / P[h][0])) if share(n, h) > 0 else "     ." for h in hs))
print("\n h  refuelled rows  log2 share   largest log2 ratio over n <= 50 (width)   2-sigma of the refuelled count, in bits")
for h in range(2, 32):
    best = max((share(n, h), n) for n in D)
    print("%2d %12d   %7.2f      %6.2f  (n = %d)      %.2f" % (h, P[h][1], math.log2(P[h][0]), math.log2(best[0] / P[h][0]), best[1], 2 / math.sqrt(P[h][1]) / math.log(2)))
