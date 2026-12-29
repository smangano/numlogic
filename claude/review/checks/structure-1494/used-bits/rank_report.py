#!/usr/bin/env python3
"""Read the output of solo_vs_fuel and compare the two rank laws.
   python3 rank_report.py FILE [FILE ...]
For eps = 2^-1 .. 2^-10:  share of inputs whose rank is below eps*(rows per input), for the solo orbit and for the
held-out refuelled row, their ratio and a two-sigma band of the ratio (binomial)."""
import sys, math
for fn in sys.argv[1:]:
    rows = []
    with open(fn) as f:
        head = f.readline().strip()
        for line in f:
            rows.append(tuple(map(int, line.split())))
    M = int(head.split("rows_per_x=")[1].split()[0])
    N = len(rows)
    print(head, " inputs", N)
    over = sum(1 for r in rows if r[0] == 999); unf = sum(1 for r in rows if r[6] >= 200000)
    late = sum(1 for r in rows if r[0] > r[1])
    print("  solo: mean climb %.4f, climbs past tick T in %d inputs (%.2e), over 122 bits %d, no repeat found %d, longest wait %d ticks"
          % (sum(r[0] for r in rows if r[0] < 999)/N, late, late/N, over, unf, max(r[6] for r in rows)))
    print("  held-out refuelled row: mean climb %.4f" % (sum(r[2] for r in rows)/N))
    taus = sorted(r[5] for r in rows if r[5] > 0)
    print("  first tick with a different move: quartiles %d %d %d, none within T: %d" % (taus[len(taus)//4], taus[len(taus)//2], taus[3*len(taus)//4], N-len(taus)))
    # tails of the climb
    print("  climb >= h:   solo   refuelled")
    for h in (1, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20):
        a = sum(1 for r in rows if r[0] >= h); b = sum(1 for r in rows if r[2] >= h)
        if a or b: print("   %2d  %8d  %8d" % (h, a, b))
    print("  eps      solo      held-out   ratio  (2 sigma)")
    for k in range(1, 11):
        thr = M / 2**k
        a = sum(1 for r in rows if r[3] < thr); b = sum(1 for r in rows if r[4] < thr)
        if a == 0 or b == 0:
            print("  2^-%-2d %9d %9d" % (k, a, b)); continue
        print("  2^-%-2d %9.6f %9.6f   %.3f  (%.3f)" % (k, a/N, b/N, a/b, 2*(a/b)*math.sqrt(1/a+1/b)))
    a = sum(1 for r in rows if r[3] == 0); b = sum(1 for r in rows if r[4] == 0)
    print("  rank 0 (no refuelled row climbs as high): solo %d, held-out %d" % (a, b))
