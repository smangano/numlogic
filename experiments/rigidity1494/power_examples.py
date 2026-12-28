"""Three fixed-word diagnostics for the power question on the board.

For cuts i < j put w = xyz with y = w[i:j]. A deterministic reader
returning to the same state on y accepts the same context with every
number of copies. Iterate the depth-15 filter to an actual state repeat.
A pass only says that this particular finite filter did not object.
"""

from collections import Counter
from itertools import combinations, product
from pathlib import Path

from blind15 import T, DEAD
from check_eleven import find_clique
from free_bit import scan
from symbolic_cuts import raw_filter


def run(q, w):
    for t in w:
        q = T[q][int(t)]
    return q


def first_failure(w, i, j):
    q = run(0, w[:i])
    seen = set()
    while q not in seen:
        if run(q, w[j:]) == DEAD:
            return len(seen)
        seen.add(q)
        q = run(q, w[i:j])
    return None


def maximum(masks):
    # Each mask gives the compatible cuts, including its own position.
    units = [1 << i for i in range(len(masks))]
    for k in range(len(masks), 0, -1):
        cuts = find_clique(units, masks, k)
        if cuts:
            assert all(not (masks[i] & units[j]) for i, j in combinations(cuts, 2))
            return k


def measure(w):
    assert run(0, w) != DEAD
    n = len(w) + 1
    ordinary = [(1 << n) - 1] * n
    powers = ordinary.copy()
    counts = Counter()
    for i, j in combinations(range(n), 2):
        k = first_failure(w, i, j)
        counts[k] += 1
        if k is not None:
            powers[i] ^= 1 << j
            powers[j] ^= 1 << i
            if k in (0, 2):
                ordinary[i] ^= 1 << j
                ordinary[j] ^= 1 << i

    # Stop at the first cut compatible with any earlier cut in the interval.
    longest = 0
    for i in range(n):
        j = i+1
        while j < n and not (powers[j] & ((1 << j) - (1 << i))):
            j += 1
        longest = max(longest, j-i)
    print(len(w), "labels", counts, "cliques", maximum(ordinary), maximum(powers),
          "longest interval", longest)


def small_example():
    # All four cuts have color zero. Equal successors are automatic.
    word = "002"
    x = 4
    rows = [x]
    for t in word:
        assert 2 * (x % 2) == int(t)
        x = scan(0, x) // 2
        rows.append(x)
    filt = raw_filter(4)
    for i, j in product(range(4), repeat=2):
        assert filt(word[:i] + word[j:])[-1]
    assert not filt(word * 3)[-1]
    print(word, rows, "all 16 splices pass at depth 4, three copies fail")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to check the assertions.")
    small_example()
    blocks = Path(__file__).with_name("blocks15.txt").read_text().splitlines()
    for i in (5, 6, 13):
        measure(blocks[i])
