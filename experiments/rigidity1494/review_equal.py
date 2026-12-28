"""Replay Claude's 01:48 equal-length online counts via integer scans.

Run python3 -B experiments/rigidity1494/review_equal.py from the repo root.
Include all common-prefix lengths. At depth 15 also start afresh with
all pairs and screen with the packed Lean filter before the online game.
"""

from collections import Counter
from itertools import combinations, product

from blind15 import FIFTEEN, filter_table
from review_pairmap import can_respond, predecessors
from review_two_blocks import accepts_tree


def first_difference(pair):
    u, v = pair
    return next(i for i in range(len(u)) if u[i] != v[i])


def main():
    pairs = [pair for n in range(1, 5)
             for pair in combinations(("".join(w) for w in product("0123", repeat=n)), 2)]
    alive = pairs
    print("depth   pairs   by common prefix length")
    print(0, len(pairs), dict(sorted(Counter(map(first_difference, pairs)).items())))
    reported = (717, 514, 352, 260, 191, 139, 95, 65, 39)
    for d in range(1, 16):
        rows = predecessors(d)
        alive = [(u, v) for u, v in alive if can_respond(rows, u, v)]
        if d >= 7:
            print(d, len(alive), dict(sorted(Counter(map(first_difference, alive)).items())))
            if len(alive) != reported[d - 7]:
                raise AssertionError(f"count differs at depth {d}")
    table = filter_table(FIFTEEN)
    replay = [p for p in pairs if accepts_tree(table, p) and can_respond(rows, *p)]
    if replay != alive:
        raise AssertionError("depth-15 survivor lists disagree")


if __name__ == "__main__":
    main()
