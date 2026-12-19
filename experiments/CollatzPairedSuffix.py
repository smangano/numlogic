"""Check the two extreme paired descent examples in the Boolean review.

Run with python3 -B experiments/CollatzPairedSuffix.py. See
notes/boolean-iteration-prior-art.md for the bound and the residue reduction.
Only exact-width inputs are covered. No sampling or full seed scan.
"""

from fractions import Fraction


def step(x):
    return (3 * x + 1) // 2 if x % 2 else x // 2


def check(n, j, seed, expected):
    # At a first failure of the multiplier test, all earlier states
    # must still be at least the initial seed.
    lower = 2 ** (n - 1)
    error = Fraction(3 * lower + 1, 3 * lower)
    for t in range(1, n + 1):
        for h in range(t + 1):
            if 3**h < 2**t:
                assert 3**h * error**t < 2**t
    total, = [h for h in range(n + 1) if 2**n <= 3**h < 2**(n + 1)]
    assert 3**total * error**n < 2**(n + 1)

    def suffix(y, h):
        for t in range(j + 1, n + 1):
            h += y % 2
            y = step(y)
            if 3**h < 2**t:
                return None
        return y if h == total else None

    # Overapproximate the possible prefixes by keeping just their odd counts.
    rows = []
    for a in range(min(j, total) + 1):
        if 3**a < 2**j:
            continue
        for u in range(2 ** (n - j)):
            left = suffix(u, a)
            right = suffix(u + 3**a, a)
            if left is not None and right is not None:
                rows.append((a, u, right - left))
    assert rows == expected

    # A real pair demonstrates that the universal statement is nonvacuous.
    def endpoint(x):
        assert lower <= x < 2 * lower
        y = x
        for _ in range(n):
            y = step(y)
            assert y >= x
        assert y < 2 * x
        return y

    other = seed ^ (1 << j)
    assert other > seed
    ends = endpoint(seed), endpoint(other)
    assert {d for _, _, d in rows} == {ends[1] - ends[0]}
    print(f"n={n}, j={j}, (a,u,difference)={rows}")
    print(f"  {(seed, other)} -> {ends}")


if __name__ == "__main__":
    check(20, 15, 528543, [(11, 17, 49823)])
    check(22, 16, 2097223, [(11, 51, 74734), (12, 49, 74734), (13, 21, 74734)])
