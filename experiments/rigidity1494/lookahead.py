"""Replay the 000 / 21 delay control without a prefix.

At a cut the first k future choices have already been revealed. Each
additional choice is adversarial. The player chooses the next boundary
after seeing it. Only the indicated lift depth is tested in each game.
"""

from functools import lru_cache
from itertools import product

from blind15 import SIXTEEN, filter_table
from review_pairmap import before, predecessors
from short_loops import first_failure
from symbolic_cuts import raw_filter

PAIR = ("000", "21")


def game(rows, pair, k):
    @lru_cache(maxsize=512)
    def pre(i, target):
        return frozenset(before(rows, target, pair[i]))

    full = frozenset(range(len(rows[0])))
    live = {w: full for w in product(range(2), repeat=k)}
    rounds = 0
    while all(live.values()):
        new = {}
        for w in live:
            left, right = w + (0,), w + (1,)
            new[w] = pre(left[0], live[left[1:]]) & pre(right[0], live[right[1:]])
        rounds += 1
        if new == live:
            return True, rounds, min(map(len, live.values()))
        live = new
    return False, rounds, 0


def main():
    for d, windows in ((14, (0,)), (15, range(7))):
        rows = predecessors(d)
        for k in windows:
            won, rounds, smallest = game(rows, PAIR, k)
            print(f"depth {d}, lookahead {k}: {won}, rounds {rounds}, "
                  f"smallest initial set {smallest}")
            if won != (d == 14 or k == 6):
                raise AssertionError("unexpected delay outcome")
    bits = first_failure(filter_table(SIXTEEN), *PAIR)
    word = "".join(PAIR[int(b)] for b in bits)
    print(f"depth 16, losing branch {bits}: {word}")
    if bits != "1101110001111" or raw_filter(16)(word)[-1]:
        raise AssertionError("unexpected depth-16 result")


if __name__ == "__main__":
    main()
