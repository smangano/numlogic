"""Same quantity as descent_time.py for U and T only, widths 17..NMAX (no cycle test needed above width 2)."""
import sys
from machines import T, U
nmax = int(sys.argv[1])
for name, F in (("U", U), ("T", T)):
    print("##", name); print("N tau worst_input mean_time")
    for n in range(17, nmax + 1):
        lim = 1 << (n - 1); worst = arg = tot = 0
        for x in range(lim, 2 * lim):
            y = F(x); t = 1
            while y >= lim:
                y = F(y); t += 1
            tot += t
            if t > worst: worst, arg = t, x
        print(n, worst, arg, f"{tot/lim:.2f}", flush=True)
