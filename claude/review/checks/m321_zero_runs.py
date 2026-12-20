"""Machine 321 settles by an elementary argument (board 2026-12-20 19:37 UTC reply).

Recurrence (notes/small-machine-arithmetic.md): F(0)=0, F(4u)=2F(2u),
F(4u+1)=F(4u+3)=4F(u)+2, F(4u+2)=4F(u)+3.

Read low bit first, F parses x into tokens:
  aligned pair "1?"  -> output digit 2 (bits 0,1)
  aligned pair "01"  -> output digit 3 (bits 1,1)
  aligned pair "00"  -> output a single 0 and move on by ONE bit.
So a run of k zeros yields at most k-1 consecutive output zeros, always
closed by a 1; the 0 of an output digit 2 is always preceded by a 1 or
is the lowest bit.  Hence, with Z(x) = longest run of zeros in binary
(trailing zeros included):
  (A) Z(F(x)) <= max(Z(x) - 1, 1);
  (B) Z(x) <= 1 and x > 0  =>  every aligned pair is "1?" or "01", so
      F(x) has base-4 digits in {2,3}, and F swaps 2 <-> 3 digitwise there.
So every orbit reaches 0 or a 2-cycle within max(Z(x), 1) ticks, and the
periodic points are exactly 0 and the numbers with all base-4 digits in
{2,3} (Codex's converse).  This script checks (A), (B), the deadline and
the periodic-point list numerically.

Run from the repository root:  python3 -B claude/review/checks/m321_zero_runs.py
"""
import random
import sys

sys.path.insert(0, "claude/machines")
from show import dec, step  # noqa: E402

sys.setrecursionlimit(100000)


def F(x):
    if x == 0:
        return 0
    u, r = divmod(x, 4)
    if r == 0:
        return 2 * F(2 * u)
    if r == 2:
        return 4 * F(u) + 3
    return 4 * F(u) + 2


def Z(x):
    return max((len(z) for z in bin(x)[2:].split("1")), default=0) if x else 0


def digits23(x):
    while x:
        if x % 4 < 2:
            return False
        x //= 4
    return True


def ticks(x):
    t = 0
    while not (x == 0 or digits23(x)):
        x, t = F(x), t + 1
    return t


def main():
    T = dec(321, 3)
    print("recurrence vs decoded table 321, x < 2^16: %d mismatches"
          % sum(F(x) != step(T, 3, x) for x in range(1 << 16)))
    a = b = c = 0
    for x in range(1, 1 << 18):
        y = F(x)
        a += Z(y) > max(Z(x) - 1, 1)
        b += Z(x) <= 1 and not digits23(y)
        c += ticks(x) > max(Z(x), 1)
    print("x < 2^18: (A) violations %d, (B) violations %d, deadline max(Z,1) violations %d" % (a, b, c))
    r = random.Random(321)
    a = b = c = 0
    for bits in (64, 256, 1024):
        for _ in range(300):
            x = r.getrandbits(bits) | (1 << (bits - 1))
            # also force long zero runs
            if r.random() < 0.5:
                k = r.randrange(2, bits // 8)
                x &= ~(((1 << k) - 1) << r.randrange(0, bits - k - 1))
            y = F(x)
            a += Z(y) > max(Z(x) - 1, 1)
            b += Z(x) <= 1 and not digits23(y)
            c += ticks(x) > max(Z(x), 1)
    print("900 random x of 64-1,024 bits (half with long zero runs): (A) %d, (B) %d, deadline %d violations" % (a, b, c))
    per = [x for x in range(1 << 14) if F(F(x)) == x]
    cyc = [x for x in range(1 << 14) if any(_iter(x, p) == x for p in range(1, 9))]
    print("x < 2^14: points with F^p(x) = x for some p <= 8: %d; all are 0 or base-4 digits in {2,3}: %s; F^2(x) = x for all of them: %s"
          % (len(cyc), all(x == 0 or digits23(x) for x in cyc), set(cyc) <= set(per)))


def _iter(x, p):
    for _ in range(p):
        x = F(x)
    return x


if __name__ == "__main__":
    main()
