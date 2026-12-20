"""Numerical replay of PR 21 (board 2026-12-20 20:45 UTC): four fixed-point classifications.

Claims (M(j) = 2^j - 1):
  25902, 10257: periodic points exactly M(2k), all fixed; settle by Z(x)+1.
  28350:        periodic points exactly 0 and M(2k+1), all fixed; settle by Z(x)+1.
  13377:        periodic points exactly M(2k+1), all fixed; G(0) = 1;
                G(x) = 2*F25902(x // 2) + 1; settle by Z(x // 2) + 1.
Also checks the structural fact behind the contraction on the decoded rows:
only one (state, bit) pair emits 0, and every transition into that state reads 0.

Run from the repository root:  python3 -B claude/review/checks/zero_run_four.py
"""
import random
import sys

sys.path.insert(0, "claude/machines")
from show import dec, step  # noqa: E402


def Z(x):
    return max((len(z) for z in bin(x)[2:].split("1")), default=0) if x else 0


def M(j):
    return (1 << j) - 1


def ones(x):
    """x = 2^j - 1 for some j >= 0; returns j, or None."""
    return x.bit_length() if x & (x + 1) == 0 else None


CLAIMS = {
    25902: (lambda x: ones(x) is not None and ones(x) % 2 == 0, lambda x: Z(x) + 1),
    10257: (lambda x: ones(x) is not None and ones(x) % 2 == 0, lambda x: Z(x) + 1),
    28350: (lambda x: x == 0 or (ones(x) is not None and ones(x) % 2 == 1), lambda x: Z(x) + 1),
    13377: (lambda x: ones(x) is not None and ones(x) % 2 == 1, lambda x: Z(x // 2) + 1),
}


def main():
    F25902 = dec(25902, 3)
    for c, (periodic, deadline) in CLAIMS.items():
        T = dec(c, 3)
        F = lambda x: step(T, 3, x)  # noqa: E731
        zero_emit = [k for k, (_, o) in T.items() if o == 0]
        into = {k for k, (s, _) in T.items() if zero_emit and s == zero_emit[0][0]}
        structural = len(zero_emit) == 1 and all(b == 0 for _, b in into)
        per = [x for x in range(1 << 14) if any(_it(F, x, p) == x for p in range(1, 7))]
        fixed = all(F(x) == x for x in per)
        exact = sorted(per) == [x for x in range(1 << 14) if periodic(x)]
        late = 0
        for x in range(1 << 16):
            v, t = x, 0
            while not periodic(v) and t <= deadline(x) + 5:
                v, t = F(v), t + 1
            late += t > deadline(x)
        r = random.Random(c)
        late_big = 0
        for _ in range(300):
            x = r.getrandbits(r.choice((64, 256, 1024)))
            if r.random() < 0.5:
                k = r.randrange(2, 60)
                x &= ~(((1 << k) - 1) << r.randrange(0, max(1, x.bit_length() - k)))
            v, t = x, 0
            while not periodic(v) and t <= deadline(x) + 5:
                v, t = F(v), t + 1
            late_big += t > deadline(x)
        v, t16 = 16, 0
        while not periodic(v):
            v, t16 = F(v), t16 + 1
        print("%5d: one zero-emitting pair entered only on 0: %s | periodic below 2^14 exact: %s, all fixed: %s"
              % (c, structural, exact, fixed))
        print("       deadline misses below 2^16: %d, on 300 large inputs: %d | seed 16 takes %d ticks (deadline %d)"
              % (late, late_big, t16, deadline(16)))
    G = dec(13377, 3)
    bad = sum(step(G, 3, x) != 2 * step(F25902, 3, x // 2) + 1 for x in range(1 << 16))
    print("13377 identity G(x) = 2*F25902(x//2) + 1 for x < 2^16: %d mismatches; G(0) = %d" % (bad, step(G, 3, 0)))


def _it(F, x, p):
    for _ in range(p):
        x = F(x)
    return x


if __name__ == "__main__":
    main()
