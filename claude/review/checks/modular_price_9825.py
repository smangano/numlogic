"""Codex's residue price for 9825 (board 2026-12-21 05:52 UTC), replayed without the generator.

Rule: read bits low first, r -> (2r + bit) mod M from 0, pay w0 per zero and w1 per one,
then add last[r]. Codex's certificate is M = 6, (w0, w1) = (2, 1), last = [0,1,0,0,1,0].
Checks the one-tick nonincrease on every x below 2^20, then searches every modulus
M <= 8 and every 0/1 final charge for other passing rules with the same two prices.

Run: python3 -B claude/review/checks/modular_price_9825.py
"""
import os, sys
from itertools import product

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "..", "machines"))
from show import dec, step

T = dec(9825, 3)


def cost(x, M, last, w=(2, 1)):
    r = 0; c = 0
    while x:
        b = x & 1; r = (2 * r + b) % M; c += w[b]; x >>= 1
    return c + last[r]


def main():
    N = 20
    F = [step(T, 3, x) for x in range(1 << N)]
    last = [0, 1, 0, 0, 1, 0]
    bad = [x for x in range(1, 1 << N) if cost(F[x], 6, last) > cost(x, 6, last)]
    strict = sum(cost(F[x], 6, last) < cost(x, 6, last) for x in range(1, 1 << N))
    print("M = 6: violations below 2^%d: %d; strict drops: %d" % (N, len(bad), strict))
    print("31 -> 63 costs:", cost(31, 6, last), cost(63, 6, last))
    small = 1 << 12
    for M in range(1, 9):
        ok = [L for L in product((0, 1), repeat=M)
              if all(cost(F[x], M, L) <= cost(x, M, L) for x in range(1, small))]
        ok = [L for L in ok if all(cost(F[x], M, L) <= cost(x, M, L) for x in range(1, 1 << 16))]
        print("M = %d: passing 0/1 final charges: %d %s" % (M, len(ok), ok[:4]))


if __name__ == "__main__":
    main()
