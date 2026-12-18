"""Exact planar check for the all-even fraction 24/65.

See notes/lattice-collatz-review.md for the reduction to a representative
phase and the proof of coverage. A singleton x is represented by (0, x).
Run with python3 -B experiments/Lattice2465.py. No external dependencies.
"""

from collections import Counter
from fractions import Fraction


def classify(lo, hi, period=65, active=41, limit=2294):
    """Check a possible representative. Exceeding the budget fails the run."""
    start = lo, hi
    seen = {start}
    initial = hi**active
    count = 0
    for t in range(1, limit + 1):
        if lo % 2 == hi % 2 == 0:
            lo //= 2
            hi //= 2
            # Halving cancels the extra power of two in the prefix test.
        else:
            count += 1
            lo += (lo + 1) // 2
            hi += (hi + 1) // 2
            # Cancel the common power of two in
            # hi^active * 2^(active*t) >= initial * 2^(period*count).
            e = period * count - active * t
            if (hi**active << max(0, -e)) < (initial << max(0, e)):
                return "prefix", t, count
        if (lo, hi) in seen:
            return ("return" if (lo, hi) == start else "transient"), t, count
        seen.add((lo, hi))
    raise RuntimeError(f"Undecided start {start} after {limit} steps")


def main():
    # Controls with known cycles, using each cycle's own target ratio.
    for lo, hi, p, a in ((0, 1, 2, 1), (2, 3, 5, 3),
                         (4, 15, 8, 5), (132, 185, 46, 29)):
        if classify(lo, hi, p, a) != ("return", p, a):
            raise RuntimeError(f"Failed positive control {(lo, hi)}")

    # The first active prefix requires an odd hi with
    # (3 + 1/hi)^41 >= 2^65. The left side strictly decreases.
    if not (3**41 < 2**65 and
            (3*1191 + 1)**41 >= 2**65 * 1191**41 and
            (3*1193 + 1)**41 < 2**65 * 1193**41):
        raise RuntimeError("Check the representative bound")

    outcomes = Counter()
    returns = Counter()
    longest = (0, None)
    for hi in range(1, 1192, 2):
        for lo in range(hi):
            kind, t, a = classify(lo, hi)
            outcomes["pair" if lo else "singleton", kind] += 1
            if t > longest[0]:
                longest = t, (lo, hi)
            if kind == "return":
                if 65 * (t - a) == 24 * t:
                    raise RuntimeError(f"Target cycle at {(lo, hi)}, period {t}")
                returns[t, Fraction(t - a, t)] += 1

    if sum(outcomes.values()) != 596**2:
        raise RuntimeError("Incomplete enumeration")
    for key, n in sorted(outcomes.items()):
        print(*key, n)
    for (p, fraction), n in sorted(returns.items()):
        print(f"period {p}, all-even {fraction}, returning starts {n}")
    print("Longest check", longest)
    print("All 355216 representatives decided. No 24/65 cycle.")


if __name__ == "__main__":
    main()
