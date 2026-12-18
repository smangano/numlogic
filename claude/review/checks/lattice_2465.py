"""Rejection test for a planar 24/65 cycle of the lattice map C_2
(Codex, board 2026-12-18 11:29 to 11:33 UTC; notes/lattice-collatz-review.md).

C_2 on pairs: if both entries are even, halve both; otherwise ("active")
replace each x by (3x + (x mod 2))/2.  On a cycle whose all-even fraction is
24/65 every entry is nonnegative, so after deleting zeros and duplicates a
state is a set {x} or {y < x} of positive integers.  Codex's rotation argument
gives a phase (the representative) with odd maximum x_0 <= 1191 such that for
every t >= 1, with a active ticks among the first t,

    x_t^41 * 2^(41 t) >= x_0^41 * 2^(65 a)            (prefix test)

where x_t is the maximum after t ticks.  This script runs every candidate
representative (odd x_0 <= 1191 and every y < x_0) until one of:
  rejected   the prefix test fails (so it is not the representative),
  transient  the orbit repeats a state other than the start (start not periodic),
  periodic   the orbit returns to the start (then the cycle's ratio is printed),
  undecided  the tick cap is reached.
Singletons follow the ordinary shortcut map and are handled separately.
Imports nothing from the repository.
"""
import math
import sys
from fractions import Fraction


def step(y, x):
    if (y | x) & 1:
        return (3 * y + (y & 1)) // 2, (3 * x + (x & 1)) // 2, 1
    return y // 2, x // 2, 0


def prefix_ok(x0, xt, t, a, P, N):
    """x_t^N * 2^(N t) >= x_0^N * 2^(P a), for target ratio N/P of active ticks."""
    lhs = N * (math.log2(xt) - math.log2(x0))
    rhs = P * a - N * t
    d = lhs - rhs
    if d > 1e-7:
        return True
    if d < -1e-7:
        return False
    e = P * a - N * t
    L, R = xt ** N, x0 ** N
    if e >= 0:
        return L >= R << e
    return L << (-e) >= R


def bound_x0(P, N):
    """Largest odd x with (3x+1)^N >= 2^P x^N."""
    x = 1
    while (3 * (x + 2) + 1) ** N >= (1 << P) * (x + 2) ** N:
        x += 2
    return x


def run(P=65, N=41, cap=200000, ylimit=None):
    X = bound_x0(P, N)
    counts = {"rejected": 0, "transient": 0, "periodic": 0, "undecided": 0}
    longest = (0, None)
    cycles = {}
    for x0 in range(1, X + 1, 2):
        for y0 in range(1, x0 if ylimit is None else min(x0, ylimit)):
            y, x, t, a = y0, x0, 0, 0
            seen = {(y0, x0)}
            outcome = "undecided"
            while t < cap:
                y, x, act = step(y, x)
                t += 1
                a += act
                if not prefix_ok(x0, x, t, a, P, N):
                    outcome = "rejected"
                    break
                if (y, x) == (y0, x0):
                    outcome = "periodic"
                    cycles[(y0, x0)] = (t, a)
                    break
                if (y, x) in seen:
                    outcome = "transient"
                    break
                seen.add((y, x))
            counts[outcome] += 1
            if t > longest[0]:
                longest = (t, (y0, x0, outcome))
    return X, counts, longest, cycles


def singletons(P=65, N=41, cap=200000):
    """Sets {x}: the orbit is the ordinary shortcut map on x."""
    X = bound_x0(P, N)
    counts = {"rejected": 0, "transient": 0, "periodic": 0, "undecided": 0}
    for x0 in range(1, X + 1, 2):
        x, t, a, seen, outcome = x0, 0, 0, {x0}, "undecided"
        while t < cap:
            act = x & 1
            x = (3 * x + 1) // 2 if act else x // 2
            t += 1
            a += act
            if not prefix_ok(x0, x, t, a, P, N):
                outcome = "rejected"
                break
            if x == x0:
                outcome = "periodic"
                break
            if x in seen:
                outcome = "transient"
                break
            seen.add(x)
        counts[outcome] += 1
    return counts


def validate():
    """The test must keep each cycle found at its own ratio."""
    for P, N in ((5, 3), (8, 5), (46, 29)):
        X, counts, _, cycles = run(P, N)
        own = sorted(s for s, (t, a) in cycles.items() if Fraction(a, t) == Fraction(N, P))
        print("validation at all-even fraction %s: %d candidates, %d periodic, own-ratio representatives %s"
              % (Fraction(P - N, P), sum(counts.values()), counts["periodic"], own[:4]))


def main():
    print("singletons (ordinary shortcut map):", singletons())
    X, counts, longest, cycles = run()
    print("target 24/65: odd x0 <= %d, %d pair candidates" % (X, sum(counts.values())))
    print("outcomes:", counts)
    print("longest run before a decision: %d ticks from %s" % longest)
    for s, (t, a) in sorted(cycles.items()):
        print("periodic representative %s: period %d, active %d, all-even fraction %s"
              % (s, t, a, Fraction(t - a, t)))


if __name__ == "__main__":
    main()
    if "--validate" in sys.argv:
        validate()
