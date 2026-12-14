#!/usr/bin/env python3
"""Three checks behind the generating-function note.

  checks.py precision      lowfreq.py in double precision against 80 digits
  checks.py dual J         e(h y / 2^j) against the 3-adic (Syracuse) phase, all words of sum J
  checks.py count L        odd seeds below 2^L in E_{L+k}, against |E_{L+k}| / 2^k
"""
import cmath
import math
import sys

import numpy as np

import lowfreq


def precision():
    import mpmath as mp
    mp.mp.dps = 80
    phi = (1 + mp.sqrt(5)) / 2
    for h, J in ((1, 120), (7, 200), (3, 400)):
        inv3 = pow(3, -1, 1 << (J + 1))
        cs = [h]
        for _ in range(J + 1):
            cs.append(cs[-1] * inv3 % (1 << (J + 1)))
        row = [mp.mpc(0)] * (J + 2)
        row[0] = mp.mpc(1)
        for i in range(J - 1, -1, -1):
            new = [mp.mpc(0)] * (J + 2)
            new[0] = mp.mpc(1)
            for m in range(1, J - i + 1):
                c = cs[i + 1] & ((1 << m) - 1)
                s = row[m - 1] / phi + (row[m - 2] / phi ** 2 if m >= 2 else 0)
                new[m] = mp.expjpi(-2 * mp.mpf(c) / (1 << m)) * s
            row = new
        exact = abs(row[J]) * phi ** J / mp.fib(J + 1)
        print(f"h={h} j={J}  80 digits: {mp.nstr(exact, 10)}   double: {lowfreq.nu(h, J)[J]:.9e}")


def words(total):
    """Compositions of `total` into parts 1 and 2."""
    if total == 0:
        yield ()
        return
    for a in (1, 2):
        if a <= total:
            for rest in words(total - a):
                yield (a,) + rest


def dual(J):
    worst = 0.0
    n = 1 << J
    for h in (1, 5, 7):
        for w in words(J):
            K = len(w)
            # 2-adic side: y = -sum_{i=1..K} 3^-i 2^(A_{i-1}) mod 2^J
            y, A = 0, 0
            for i, a in enumerate(w, start=1):
                y -= pow(3, -i, n) << A
                A += a
            y %= n
            # 3-adic side: Z = sum_i 3^(K-i) 2^-(J - A_{i-1}) mod 3^K
            q = 3 ** K
            Z, A = 0, 0
            for i, a in enumerate(w, start=1):
                Z += 3 ** (K - i) * pow(2, -(J - A), q)
                A += a
            Z %= q
            d = abs(cmath.exp(2j * math.pi * h * y / n) - cmath.exp(2j * math.pi * h * Z / q))
            worst = max(worst, d)
    print(f"J={J}: largest |e(h y/2^J) - e(h Z/3^K)| over all words, h in (1,5,7): {worst:.3e}"
          f"   (4/3)^J/2^J*2pi*7 = {2 * math.pi * 7 * (2 / 3) ** J:.3e}")


def count(L):
    # E_L by the recursion E_j = g_1(E_{j-1}) u g_2(E_{j-2})
    prev2, prev1 = np.zeros(0, dtype=np.uint64), np.zeros(1, dtype=np.uint64)
    for j in range(1, L + 1):
        mask = np.uint64((1 << j) - 1)
        inv3 = np.uint64(pow(3, -1, 1 << j))
        one = np.uint64(1)
        a = ((prev1 * np.uint64(2) - one) * inv3) & mask
        b = ((prev2 * np.uint64(4) - one) * inv3) & mask if j >= 2 else prev2
        prev2, prev1 = prev1, np.concatenate([a, b])
    seeds = [int(x) for x in prev1]
    tmax = 3 * L + 40
    alive = [0] * (tmax + 2)
    for r in seeds:
        z, A = r, 0
        while z != 1:
            g = ((3 * z + 1) & -(3 * z + 1)).bit_length() - 1
            if g > 2:
                break
            z = (3 * z + 1) >> g
            A += g
        if z == 1:
            continue                    # reaches the cycle 1: not a candidate, left out
        # r lies in E_t exactly for t <= A + 2
        for t in range(L, min(A + 2, tmax) + 1):
            alive[t] += 1
    fib = [0, 1]
    while len(fib) < tmax + 3:
        fib.append(fib[-1] + fib[-2])
    print(f"L={L}: |E_L| = {len(seeds)} = F_{L + 1}")
    print("k  seeds below 2^L in E_(L+k)   |E_(L+k)|/2^k   ratio")
    for k in range(0, tmax - L, 4):
        model = fib[L + k + 1] / 2 ** k
        if alive[L + k] == 0 and model < 0.3:
            break
        print(k, alive[L + k], f"{model:.1f}", f"{alive[L + k] / model:.3f}")


if __name__ == "__main__":
    if sys.argv[1] == "precision":
        precision()
    elif sys.argv[1] == "dual":
        dual(int(sys.argv[2]))
    else:
        count(int(sys.argv[2]))
