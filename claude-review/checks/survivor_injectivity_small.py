"""Lemma-free injectivity check: for every width n <= 24 and tick i <= n, sort
the endpoints T^i x of all n-bit seeds x > 1 that survive i ticks and look for
repeats.  No window and no use of the fibre lemma.  Imports nothing from the
repository; needs NumPy."""
import numpy as np

def run(n):
    x = np.arange(max(2, 1 << (n - 1)), 1 << n, dtype=np.int64)
    y, worst = x.copy(), 1
    for i in range(1, n + 1):
        y = np.where(y & 1 == 1, (3 * y + 1) >> 1, y >> 1)
        keep = y >= x
        x, y = x[keep], y[keep]
        if len(y) > 1:
            s = np.sort(y)
            if (s[1:] == s[:-1]).any():
                worst = 2
                print("COLLISION width", n, "tick", i)
    return len(x), worst

if __name__ == "__main__":
    total = 0
    for n in range(2, 25):
        a, worst = run(n)
        total += a
        if worst > 1 or n % 4 == 0:
            print("width %2d: n-tick survivors %7d, largest fibre %d" % (n, a, worst))
    print("widths 2..24 checked at every tick 1..n")
