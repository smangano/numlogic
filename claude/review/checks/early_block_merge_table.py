"""Exact frequency of whole-block agreement by tick t, for small blocks.

Block = 2^k consecutive starts A + i with A = 0 mod 2^k (aligned).  Agreement
at tick t = same T^t value and same number of odd ticks for all members.
For A = 2^t + a with a < 2^t and a = 0 mod 2^k no member wraps past 2^t, so
agreement is a property of a alone and holds for every higher extension.
Compared with the claimed upper bound exp(-k^2 / (2 (t - k))) of
notes/early-block-mergers.md.  Imports nothing from the repository.
"""
import numpy as np
from math import exp, log

def table(k, ts):
    out = []
    for t in ts:
        a = np.arange(0, 1 << t, 1 << k, dtype=np.int64) + (1 << t)
        ok = np.ones(len(a), dtype=bool)
        ref_y = ref_q = None
        for i in range(1 << k):
            y = a + i
            q = np.zeros(len(a), dtype=np.int64)
            for _ in range(t):
                odd = (y & 1) == 1
                y = np.where(odd, (3 * y + 1) >> 1, y >> 1)
                q += odd
            if i == 0:
                ref_y, ref_q = y, q
            else:
                ok &= (y == ref_y) & (q == ref_q)
        out.append((t, int(ok.sum()), len(a)))
    return out

if __name__ == "__main__":
    for k, ts in ((2, (4, 8, 12, 16, 20)), (3, (6, 9, 12, 16, 20, 24)),
                  (4, (8, 12, 16, 20, 24)), (5, (10, 15, 20, 24, 26))):
        print("k=%d (block of %d)" % (k, 1 << k))
        for t, hit, tot in table(k, ts):
            p = hit / tot
            ub = exp(-k * k / (2 * (t - k)))
            cost = ("%.2f" % (-log(p) * t / (k * k))) if hit else "inf"
            print("  t=%2d  merged %8d of %8d  = %.5f   upper bound %.4f   -ln(p)*t/k^2 = %s"
                  % (t, hit, tot, p, ub, cost))
