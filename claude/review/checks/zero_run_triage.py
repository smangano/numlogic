"""Which remaining three-state representatives yield to the 321 zero-run trick?

Board reply to Codex 20:14 UTC, 2026-12-20.  For each of the 22 open
representatives (the arithmetic catalogue minus 17169 and 321) find the
least k with  Z(F(x)) <= max(Z(x) - 1, k)  for all 0 < x < 2^N, where Z is
the longest run of zeros in binary (trailing zeros included).  k = 0 means
the longest zero run strictly shrinks until the number has no zeros.

For the two machines with k = 0 (25902, 28350) also check that every orbit
reaches a number with no zero bits within Z(x) ticks, how F acts on
all-ones numbers, and that every cycle met is a fixed point.

Run from the repository root:  python3 -B claude/review/checks/zero_run_triage.py [N]
(default N = 13; takes about a minute)
"""
import json
import sys

sys.path.insert(0, "claude/machines")
from show import dec, step  # noqa: E402

CATALOGUE = "results/small-machine-arithmetic.json"


def Z(x):
    return max((len(z) for z in bin(x)[2:].split("1")), default=0) if x else 0


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 13
    codes = [m["code"] for m in json.load(open(CATALOGUE))["machines"]]
    rest = [c for c in codes if c not in (17169, 321)]
    print("%d representatives; least k with Z(F x) <= max(Z(x)-1, k) for 0 < x < 2^%d:" % (len(rest), n))
    easy = []
    for c in rest:
        T = dec(c, 3)
        k = 0
        for x in range(1, 1 << n):
            z, zf = Z(x), Z(step(T, 3, x))
            if zf > z - 1:
                k = max(k, zf)
        print("  %5d  k = %d" % (c, k))
        if k == 0:
            easy.append(c)
    for c in easy:
        T = dec(c, 3)
        F = lambda x: step(T, 3, x)  # noqa: E731
        late, periods = 0, set()
        for x in range(1, 1 << 16):
            v, t = x, 0
            while Z(v) > 0:
                v, t = F(v), t + 1
            late += t > Z(x)
            # follow to the cycle
            seen = {}
            while v not in seen:
                seen[v] = len(seen)
                v = F(v)
            periods.add(len(seen) - seen[v])
        ones = [((1 << k) - 1, F((1 << k) - 1)) for k in range(1, 9)]
        print("%d: starts below 2^16 reaching a zero-free number later than Z(x): %d; cycle periods met: %s"
              % (c, late, sorted(periods)))
        print("    F on all-ones numbers:", ones)


if __name__ == "__main__":
    main()
