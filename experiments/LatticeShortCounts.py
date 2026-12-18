"""Independent check of the four additional period counts in the lattice note.

Enumerate full words backwards at each feasible active count. Check each
candidate subset by direct signed forward iteration, including least period.
No call to Claude's search, orbit lists or counting code.
"""
from collections import Counter
from itertools import combinations
from math import comb


def limit_at(q, a):
    """Largest possible minimum from the lap inequality at this active count."""
    if 3**a <= 2**q:
        raise ValueError("a negative entry forces 3^a > 2^q")
    m = 1
    while (3 * m - 1)**a <= (1 << q) * m**a:
        m += 1
    return m - 1


def returning(q, a):
    """Yield branch words and all negative labels closing at a bounded phase."""
    limit = limit_at(q, a)
    for evens in combinations(range(q), q - a):
        word = tuple(t not in evens for t in range(q))
        back = []
        for m in range(1, limit + 1):
            y = m
            for active in reversed(word):
                if active:
                    # Image of floor(3y/2) consists of 0 and 1 modulo 3.
                    if y % 3 == 2:
                        break
                    y = (2 * y + 1) // 3
                else:
                    y *= 2
            else:
                if y == m:
                    back.append(-m)
        if back:
            yield word, back


def replay(start, word):
    """Return a phase-independent tuple for a genuine orbit of this least period."""
    state, phases = start, []
    for active in word:
        if state in phases or any(x % 2 for x in state) != active:
            return None
        phases.append(state)
        if active:
            state = tuple((3 * x + x % 2) // 2 for x in state)
        else:
            state = tuple(x // 2 for x in state)
    return min(phases) if state == start else None


def reduced(q, amin):
    cycles = set()
    for a in range(amin, q + 1):
        for word, values in returning(q, a):
            # Values are in descending order, preserved under both branches.
            # Repetitions and zero padding do not change any branch choice.
            for k in range(1, len(values) + 1):
                for start in combinations(values, k):
                    key = replay(start, word)
                    if key is not None:
                        cycles.add(key)
    return Counter(map(len, cycles))


def main():
    # Exclude the all-zero tuple from the reduced counts. Add it once at q=1.
    expected = {1: {1: 1}, 3: {1: 1, 2: 3, 3: 1}, 11: {1: 1, 2: 1},
                19: {2: 15, 3: 13, 4: 4, 5: 1}}
    for q in (1, 3, 11, 19, 84, 103):
        amin = next(a for a in range(q + 1) if 3**a > 2**q)
        print(f"period {q}: a_min={amin}, M={limit_at(q, amin)}")
        if q not in expected:
            continue  # Only check the bounds for the two longer periods.
        counts = reduced(q, amin)
        if counts != expected[q]:
            raise AssertionError((q, counts, expected[q]))
        totals = [int(q == 1) + sum(c * comb(n, k) for k, c in counts.items())
                  for n in range(1, 7)]
        print(f"  reduced by size: {dict(sorted(counts.items()))}, n=1..6: {totals}")


if __name__ == "__main__":
    main()
