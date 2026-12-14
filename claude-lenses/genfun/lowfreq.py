#!/usr/bin/env python3
"""Low-frequency Fourier coefficients of the 5 mod 8 survivor residues.

nu_j(h) = W_j(h) / |E_j| for a fixed integer h, by the recursion of
spectrum.py followed along the single chain h, h/3, h/9, ... :

    V(i, m) = W_m(h 3^-i mod 2^m) / phi^m
    V(i, m) = e(-c / 2^m) (V(i+1, m-1)/phi + V(i+1, m-2)/phi^2),  c = h 3^-(i+1) mod 2^m

Cost O(j^2) per (h, j), exact integer phases.

Usage:  lowfreq.py H J [STEP]   print |nu_j(h)| for |h| <= H odd and j = STEP, 2 STEP, ..., J
        lowfreq.py --sup K J    max and sum over 0 < h < 2^K of |nu_J(h)|
        lowfreq.py --pow3 J     max over i of |nu_J(3^i)|
"""
import cmath
import math
import sys

PHI = (1 + 5 ** 0.5) / 2


def fib(n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a + b
    return a


def nu(h, J):
    """All of nu_j(h), j = 0..J, from one O(J^2) table (the chain does not depend on j)."""
    # V over m for the current i; start from i = J (only m = 0 can be reached)
    inv3 = pow(3, -1, 1 << (J + 1))
    cs = [h % (1 << (J + 1))]
    for _ in range(J + 1):
        cs.append(cs[-1] * inv3 % (1 << (J + 1)))
    # row[i][m] nonzero only for m <= J - i ... build from i = J down to 0
    row = [0j] * (J + 2)       # V(i+1, .)
    row[0] = 1 + 0j            # W_0 = 1 for every frequency
    for i in range(J - 1, -1, -1):
        c_full = cs[i + 1]
        new = [0j] * (J + 2)
        new[0] = 1 + 0j
        top = J - i
        for m in range(1, top + 1):
            c = c_full & ((1 << m) - 1)
            frac = c / (1 << m) if m < 1000 else (c >> (m - 1000)) / (1 << 1000)
            s = row[m - 1] / PHI + (row[m - 2] / PHI ** 2 if m >= 2 else 0)
            new[m] = cmath.exp(-2j * math.pi * frac) * s
        row = new
    # row[m] = W_m(h mod 2^m) / phi^m ; normalise by |E_m| = F_{m+1}
    return [abs(row[m]) * PHI ** m / fib(m + 1) if m < 1400 else abs(row[m]) * 5 ** 0.5 / PHI
            for m in range(J + 1)]


def main():
    if sys.argv[1] == "--sup":
        K, J = int(sys.argv[2]), int(sys.argv[3])
        best, total = (0.0, 0), 0.0
        for h in range(1, 1 << K):
            v = nu(h, J)[J]
            total += 2 * v
            if v > best[0]:
                best = (v, h)
        print(f"J={J} K={K} sup={best[0]:.6e} at h={best[1]}  sum over 0<|h|<2^K = {total:.4e}"
              f"  2^(K-0.3471 J) = {2 ** (K - 0.3471 * J):.4e}")
        return
    if sys.argv[1] == "--pow3":
        J = int(sys.argv[2])
        v, i = max((nu(pow(3, i, 1 << J), J)[J], i) for i in range(1, J))
        print(f"J={J} max_i |nu_J(3^i)| = {v:.4e} at i={i}  -log2/J = {-math.log2(v) / J:.4f}")
        return
    H, J = int(sys.argv[1]), int(sys.argv[2])
    step = int(sys.argv[3]) if len(sys.argv) > 3 else 20
    table = {h: nu(h, J) for h in range(1, H + 1, 2)}
    print("j " + " ".join(f"h={h}" for h in table))
    for j in range(step, J + 1, step):
        print(j, " ".join(f"{table[h][j]:.3e}" for h in table), flush=True)


if __name__ == "__main__":
    main()
