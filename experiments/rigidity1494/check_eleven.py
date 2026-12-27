"""Replay Claude's depth-12 exclusion directly on the 4,096 low rows.

The search starts with the first departure from zero, retains all later
returns and allows 13 ticks between consecutive width records. It uses
neither the minimized filter nor the C++ incremental crossing tables.
See the 27 Dec 2026 board review. Python 3.10+, no solver.
"""

from collections import Counter
from itertools import combinations

from free_bit import scan
from symbolic_cuts import raw_filter


def find_clique(forward, backward, size):
    # A prefix can join a suffix iff their possible low rows intersect.
    # Identical pairs are compatible twins. Keep an original index for each.
    index = {(p, s): i for i, (p, s) in enumerate(zip(forward, backward, strict=True))}
    pairs = list(index)
    if len(pairs) < size:
        return None
    adj = [0] * len(pairs)
    for i, j in combinations(range(len(pairs)), 2):
        p, s = pairs[i]
        q, t = pairs[j]
        if not (p & t and q & s):
            adj[i] |= 1 << j
            adj[j] |= 1 << i

    def find(pool, n):
        if n == 0:
            return []
        # Each greedy independent set contributes at most one clique
        # member. The colors bound the clique in every prefix of order.
        order = []
        remaining = pool
        count = 0
        while remaining:
            count += 1
            group = remaining
            while group:
                bit = group & -group
                i = bit.bit_length() - 1
                order.append((i, count))
                remaining ^= bit
                group &= remaining & ~adj[i]
        for i, bound in reversed(order):
            if bound < n:
                return None
            tail = find(pool & adj[i], n - 1)
            if tail is not None:
                return [index[pairs[i]], *tail]
            pool ^= 1 << i
        return None

    return find((1 << len(pairs)) - 1, size)


def main():
    run = raw_filter(12)
    counts = Counter()

    def check(w, x, width, gap):
        f = run(w)
        if not f[-1]:
            return  # Impossible prefix, even with both boundaries free.
        counts["visited"] += 1
        assert len(w) <= 157
        if gap == 13:
            # The thirteenth step did not set a new record.
            assert width < 13
            return
        back = run(w, True)
        cuts = find_clique(f, back, 10)
        if cuts is not None:
            # Check all 45 conflicts on actual positions before pruning.
            assert len(set(cuts)) == 10
            assert all(not (f[i] & back[j] and f[j] & back[i]) for i, j in combinations(cuts, 2))
            counts["reached" if width == 13 else "pruned"] += 1
            return
        assert width < 13, ("first arrival without ten incompatible cuts", w, x)
        for b in ((0, 1) if w else (1,)):
            y = scan(b, x) // 2
            new_width = max(width, y.bit_length())
            assert new_width <= width + 1
            check(w + str(2 * (x % 2) + b), y, new_width, 0 if new_width > width else gap + 1)

    check("", 0, 0, 0)
    print(counts)
    assert counts == {"visited": 8585, "pruned": 1474, "reached": 8}


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O. The replay checks each clique with assertions.")
    main()
