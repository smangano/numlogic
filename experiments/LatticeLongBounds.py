"""Small reductions for periods 84 and 103, with controls at 3, 11 and 19.

At a minimum of q * (active ticks so far) - a * (elapsed ticks), active
position i is at most floor(q*i/a). Bound the closing numerator of every
coordinate by taking every allowed bit. For a above the first feasible
count the resulting support box is tiny and can be checked directly.
"""
from itertools import combinations
from math import comb


def cutoff(q, a):
    denominator = 3**a - 2**q
    if denominator <= 0:
        raise ValueError("negative closure needs a positive denominator")
    numerator = sum((1 << (q * i // a)) * 3**(a - 1 - i) for i in range(a))
    return numerator // denominator


def first_return(start, q):
    # Use original signed coordinates. Duplicates and zeros add no decisions.
    xs = start
    for d in range(1, q + 1):
        if any(x % 2 for x in xs):
            xs = tuple((3*x + x % 2) // 2 for x in xs)
        else:
            xs = tuple(x // 2 for x in xs)
        if xs == start:
            return d
    return None


def check(q):
    a = next(b for b in range(1, q + 1) if 3**b > 2**q)
    limit = max(cutoff(q, b) for b in range(a + 1, q + 1))
    if limit > 14:
        raise ValueError("outside the small-box check")
    scanned = 0
    for k in range(1, limit + 1):
        for start in combinations(range(-limit, 0), k):
            if first_return(start, q) == q:
                raise AssertionError((q, start))
            scanned += 1
    print(f"q={q}: a>{a}, box={limit}, {scanned} nonempty supports, no first return at q")
    print(f"       a={a}, box={cutoff(q, a)}, {comb(q, a) // q} rotations for coprime q,a")


if __name__ == "__main__":
    for q in (3, 11, 19, 84, 103):
        check(q)
