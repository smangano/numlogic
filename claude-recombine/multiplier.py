"""Fix the seed and vary the multiplier:  8 w' = c w + e,  e in {0,1}  (c = 9 is the aligned-pair map).
Run: python3 multiplier.py
Part A: for a fixed seed w0, how many odd multipliers c modulo 8^n admit n steps?
        (Multiples of 8 always do, and are excluded.)
Part B: for seeds w0 < W and odd multipliers 9 <= c < C, the longest life, against log_4 of the
        number of (seed, multiplier) pairs.
"""
import math
def life(w, c, cap=400):
    n = 0
    while n < cap:
        r = (c*w) % 8
        if r == 0: w = c*w//8
        elif r == 7: w = (c*w+1)//8
        else: return n
        n += 1
    return n
print("Part A: number of odd c mod 8^n admitting n steps (n = 1..5)")
for w0 in (1, 3, 5, 7, 2, 4, 6, 8, 12, 56):  # odd seeds give exactly 2^(n-1)
    row = []
    for n in range(1, 6):
        M = 8**n
        row.append(sum(1 for c in range(1, M, 2) if life(w0, c, n) >= n))
    print("  w0=%3d:" % w0, row, " (2^n =", [2**n for n in range(1, 6)], ")")
print("Part B: longest life over 3 <= w0 < W, odd 9 <= c < C, excluding c = 9")
for W, C in ((512, 4096), (4096, 4096)):
    best = (0, 0, 0); pairs = 0; hist = {}
    for c in range(11, C, 2):
        for w0 in range(3, W):
            L = life(w0, c); pairs += 1
            hist[L] = hist.get(L, 0) + 1
            if L > best[0]: best = (L, w0, c)
    ge = lambda n: sum(v for k, v in hist.items() if k >= n)
    print("  W=%5d C=%6d: pairs %.2e, log_4(pairs) = %.1f, longest life %d at (w0, c) = (%d, %d);"
          " pairs with life >= 6: %d (model pairs/4^6 = %.0f)"
          % (W, C, pairs, math.log(pairs, 4), best[0], best[1], best[2], ge(6), pairs/4**6))
