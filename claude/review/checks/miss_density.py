"""How rare are the pairs that small ranking families miss, for shortcut Collatz?

For random 256-bit seeds x and y = T^d(x):
  A(d) = fraction with y > x                       (missed by numerical order alone)
  B(d) = fraction with width(y) - width(x) a positive multiple of L
         (missed by numerical order plus the width-residue readers with lcm L)
The large-deviation heuristic for A is 2^(-c d) with
  c = 1 - H2(log 2 / log 3) = 0.0500 bits per tick.
Imports nothing from the repository.
"""
import math, random


def main(samples=200000, depths=(20, 40, 60, 80, 100, 120, 140, 160), Ls=(6, 12), seed=20261218):
    rng = random.Random(seed)
    top = max(depths)
    A = {d: 0 for d in depths}
    B = {(L, d): 0 for L in Ls for d in depths}
    for _ in range(samples):
        x = rng.getrandbits(256) | (1 << 255)
        w = 256
        y = x
        for t in range(1, top + 1):
            y = (3 * y + 1) >> 1 if y & 1 else y >> 1
            if t in A:
                A[t] += y > x
                g = y.bit_length() - w
                for L in Ls:
                    B[(L, t)] += g > 0 and g % L == 0
    p = math.log(2) / math.log(3)
    c = 1 + p * math.log2(p) + (1 - p) * math.log2(1 - p)
    print("heuristic rate c = %.4f bits per tick; %d random 256-bit seeds" % (c, samples))
    print(" depth   y>x frac   -log2/d   " + "   ".join("gain in %dZ+ " % L for L in Ls))
    for d in depths:
        a = A[d] / samples
        row = " %4d   %9.2e   %s   " % (d, a, "%.4f" % (-math.log2(a) / d) if a else "  -   ")
        row += "   ".join("%9.2e   " % (B[(L, d)] / samples) for L in Ls)
        print(row)


if __name__ == "__main__":
    main()
