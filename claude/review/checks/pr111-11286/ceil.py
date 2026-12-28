"""Longest stretch of consecutive rows with D <= K that ends (a later row has D > K), over all start seeds below 2^n, for K = 0, 1, 2.
Stretches that last more than CAP rows are followed until the seed returns (a cycle) and counted separately."""
import sys
from m11286 import F, Dc
n = int(sys.argv[1]); CAP = 400
for K in (0, 1, 2):
    best = 0; arg = None; cyc = 0; open_ = 0; cnt = {}
    for x in range(1, 1 << n):
        y = x; t = 0
        while t <= CAP and Dc(y) <= K: y = F(y); t += 1
        if t > CAP:
            z = F(x); p = 1
            while z != x and p < 100000: z = F(z); p += 1
            if z == x: cyc += 1
            else: open_ += 1
        elif t > best: best, arg = t, x
        if t == best and t <= CAP: cnt[t] = cnt.get(t, 0) + 1
    print(f"K = {K}: longest ending stretch {best} rows (first seed {arg}, {cnt.get(best)} seeds); seeds on a cycle under the ceiling {cyc}; undecided {open_}", flush=True)
    if K == 2:
        y = arg; path = []
        for _ in range(best + 1): path.append(y); y = F(y)
        print("   that stretch passes through 472:", 472 in path, "and through 11:", 11 in path, "| start", arg, "next after stretch D =", Dc(path[-1]))
