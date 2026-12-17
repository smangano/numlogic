"""Independent check of two displayed facts in paper/ranking-entropy.md and
paper/ranking-markers.md.  Imports nothing from the repository.

1. Section 4 of ranking-entropy.md, "The last ticks": with 3^p = 1 + 2^K z,
   z odd, and y = T^(N+j) x, T^N x = v0 + 3^p (H + 2^K c), the residue
   2^e y - floor(3^a (v0 + 2^K c) / 2^D') - 3^a z 2^(K-D') H  (mod 2^K)
   is a nonnegative integer below 2^(0.92 K) whenever a <= 0.55 K.
   Everything is computed modulo 2^(4K), which is exact for the bits used.
2. Section 2 of ranking-markers.md: the exponents obtained from an
   irrationality exponent rho, for the three values of rho in the literature.
"""
import random
from math import log2

def T(x):
    return x // 2 if x % 2 == 0 else (3 * x + 1) // 2

def late_window(K=100, C0=30, trials=4000, seed=7):
    rng = random.Random(seed)
    big = 1 << (4 * K)
    worst = 0.0
    skipped = tested = 0
    for _ in range(trials):
        p = (1 << (K - 2)) + rng.randrange(1, 1 << 20) * (1 << (K - 1))
        p3 = pow(3, p, big)
        assert (p3 - 1) % (1 << K) == 0 and ((p3 - 1) >> K) % 2 == 1
        z = (p3 - 1) >> K
        v0 = rng.randrange(big)
        H = rng.randrange(1 << K)
        c = rng.randrange(1, 1 << 6)
        j = rng.randrange(int(0.99 * K), K + C0 + 1)
        x = (v0 + p3 * (H + (c << K))) % big
        y, a = x, 0
        for _ in range(j):
            a += y & 1
            y = T(y)            # exact on the low 4K - j bits
        if a > 0.55 * K:
            skipped += 1
            continue
        D = min(j, K)
        e = j - D
        main = (3 ** a * (v0 + (c << K))) // (1 << D) + 3 ** a * z * (1 << (K - D)) * H
        E = ((y << e) - main) % (1 << K)
        tested += 1
        worst = max(worst, log2(E + 1) / K)
        assert E < 2 ** (0.92 * K), (j, a, log2(E + 1) / K)
    print("late window: tested", tested, "skipped (atypical a)", skipped,
          "largest log2(E)/K = %.3f (claimed < 0.92)" % worst)

def exponents():
    r = 1 / log2(3)
    h = -r * log2(r) - (1 - r) * log2(1 - r)
    print("h = %.6f" % h)
    for name, rho in (("Wu-Wang via FQQ", 4.117), ("Rhin, large height", 7.616), ("Rhin, all heights", 13.3)):
        eta = h * h * rho / (1 + h * rho)
        crude = h * h * (1 + rho) / (h * (1 + rho) + 1)
        print("%-20s rho = %6.3f  eta = %.5f  (length-only argument %.5f)" % (name, rho, eta, crude))

if __name__ == "__main__":
    late_window()
    exponents()
