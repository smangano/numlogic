"""Three measurements for the lookahead-budget section of notes/ranking-entropy.md.

A_n(K) = number of n-bit x > 1 with T^j x >= x for all 1 <= j <= K (plus map).

1. Exact A_n(n + t) for small n: how many bits of the count does each extra
   tick remove?  The proved ceiling is log2(3) = 1.585 bits per tick; the
   fair-walk heuristic for large n is 1 - H(1/log2 3) = 0.05004 bits per tick.
2. Fibres: for fixed (n, i), how many n-bit seeds that survive i ticks share
   the same T^i x?  The note proves at most i + 1.
3. Sampled survivors at widths 200 and 400 (ballot words with the minimal odd
   count, the dominant class): bits lost per extra tick between t = 32 and 96.

Imports nothing from the repository.
"""
import random
from math import log2, ceil
import numpy as np

LAM = log2(3)
ETA = 0.05004447

def step(a):
    return np.where(a & 1 == 1, (3 * a + 1) >> 1, a >> 1)

def exact(n):
    x = np.arange(max(2, 1 << (n - 1)), 1 << n, dtype=np.int64)
    y = x.copy()
    counts, worst = {}, 1
    for j in range(1, 2 * n + 1):
        y = step(y)
        keep = y >= x
        x, y = x[keep], y[keep]
        counts[j] = len(x)
        if j <= n and len(y):
            worst = max(worst, int(np.unique(y, return_counts=True)[1].max()))
    return counts, worst

def ballot_word(n, rng):
    k = ceil(n / LAM)
    w = [1] * k + [0] * (n - k)
    rng.shuffle(w)
    best, pos, s = 0.0, 0, 0.0
    for i, b in enumerate(w):
        s += LAM * b - 1
        if s < best:
            best, pos = s, i + 1
    return w[pos:] + w[:pos]

def seed(w):
    x, a, m, t = 0, 0, 1, 0
    for b in w:
        if (a & 1) != b:
            x |= 1 << t
            a += m
        if b:
            a, m = (3 * a + 1) // 2, m * 3
        else:
            a //= 2
        t += 1
    return x, a

def sampled(n, samples, rng, marks=(32, 64, 96)):
    alive = dict.fromkeys(marks, 0)
    kept = 0
    while kept < samples:
        x, y = seed(ballot_word(n, rng))
        if x.bit_length() != n:
            continue
        kept += 1
        for t in range(1, marks[-1] + 1):
            y = (3 * y + 1) // 2 if y & 1 else y // 2
            if y < x:
                break
            if t in alive:
                alive[t] += 1
    return alive

if __name__ == "__main__":
    print("exact counts; 'bits/tick' = log2(A_n(n)/A_n(n+t)) / t")
    for n in (12, 16, 20, 24):
        c, worst = exact(n)
        row = []
        for t in (n // 4, n // 2, n):
            row.append("t=%2d: %7d (%.3f)" % (t, c[n + t], log2(c[n] / c[n + t]) / t))
        print("n=%2d A_n(n)=%8d  %s  largest fibre=%d" % (n, c[n], "  ".join(row), worst))
    rng = random.Random(20261217)
    print("sampled; heuristic %.5f bits/tick, proved ceiling %.3f" % (ETA, LAM))
    for n in (200, 400):
        s = 40000
        a = sampled(n, s, rng)
        print("n=%d samples=%d alive at 32/64/96: %d/%d/%d  bits/tick 32..96: %.4f  64..96: %.4f"
              % (n, s, a[32], a[64], a[96], log2(a[32] / a[96]) / 64, log2(a[64] / a[96]) / 32))
