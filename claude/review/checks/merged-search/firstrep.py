"""Table 1494: what the first replacement (ticks 0 to n of an n-bit input) can do, exactly, from the merged classes.

    python3 -B claude/review/checks/merged-search/firstrep.py 33        about 20 s
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import merged
N = int(sys.argv[1])
U = {bytes([0]): 1}
for n in range(1, N + 1):
    W = {}
    for u, c in U.items():
        v = merged.step(u, 1)
        W[v] = W.get(v, 0) + c
    wmax, gmax, surv, surv_in = 0, 0, 0, 0
    for v, c in W.items():
        z, top = merged.rebuild(v, n)
        w = z.bit_length()
        wmax = max(wmax, w)
        gmax = max(gmax, max(top[t] - t + 1 for t in range(n)) - n)      # largest width seen at ticks 0..n-1, minus n
        if w >= n:
            surv += 1
            surv_in += c
    if n >= 8:
        print(f"n={n:2d} classes={len(W):6d}  widest row at tick n: n + {wmax - n:2d}  largest gain at ticks below n: {gmax:2d}  "
              f"(n/4 = {n / 4:.1f}, 2n/9 = {2 * n / 9:.1f})  classes at width >= n at tick n: {surv} "
              f"({surv_in / (1 << (n - 1)):.3f} of the inputs)", flush=True)
    for u, c in U.items():
        v = merged.step(u, 0)
        W[v] = W.get(v, 0) + c
    U = W
