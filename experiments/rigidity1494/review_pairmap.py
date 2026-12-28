"""Check the two 1494 pair-map counts reported on 28 December 2026.

Run python3 -B experiments/rigidity1494/review_pairmap.py from the root.
Reversing a shared-join edge is deterministic. Check that format by
forward projection with a periodic boundary, independently of the search.

Use the integer scanner on 15 low bits. A boundary is the value of
these bits. Intersect backwards images to test whether either next block
can always be handled, before the following block is revealed.
"""

from itertools import product

from blind15 import FIFTEEN, filter_table
from free_bit import scan
from replay_lifts import project
from review_two_blocks import accepts_tree


def shared_join(words):
    """Keep parents with predecessors inside the set, until it stops changing."""
    start = {w: int(w[0]) // 2 for w in words}
    parent = {w: project(w, start[w]) for w in words}
    live = {(u, v) for u in words for v in words if u != v}
    while True:
        image = {(parent[u], parent[v]) for u, v in live if start[u] == start[v]}
        new = live & image
        if new == live:
            return live
        live = new


def predecessors(depth):
    n = 1 << depth
    rows = [[[] for _ in range(n)] for _ in range(4)]
    for p in (0, 1):
        # The two controls on the projected row have opposite output parities.
        controls = {scan(b, p) // 2: b for b in (0, 1)}
        for s in range(n):
            for b in (0, 1):
                high, t = divmod(scan(b, p * n + s) // 2, n)
                rows[2 * p + controls[high]][t].append(s)
    return rows


def before(rows, target, word):
    for tag in reversed(word):
        row = rows[int(tag)]
        target = {s for t in target for s in row[t]}
    return target


def can_respond(rows, u, v):
    # Start with every boundary. Each round allows one more arbitrary block.
    live = set(range(len(rows[0])))
    while live:
        new = before(rows, live, u) & before(rows, live, v)
        if new == live:
            return True
        live = new
    return False


def main():
    table = filter_table(FIFTEEN)
    words = ["".join(w) for n in range(1, 5) for w in product("0123", repeat=n)]
    witnesses = shared_join(words)
    commute = sum(u + v == v + u for u, v in witnesses)
    passed = sum(accepts_tree(table, pair) for pair in witnesses)
    print(f"Shared join: {len(witnesses)} ordered pairs, {commute} commute, "
          f"{passed} pass the depth-15 filter")
    if (len(witnesses), commute, passed) != (64, 64, 64):
        raise AssertionError("unexpected shared-join result")

    direct = [(u, v) for u in words for v in words
              if u[0] < v[0] and accepts_tree(table, (u, v))]
    rows = predecessors(FIFTEEN.depth)
    online = [(u, v) for u, v in direct if can_respond(rows, u, v)]
    print(f"Depth 15: {len(direct)} direct, {len(online)} online, "
          f"{len(direct) - len(online)} without an online strategy")
    print("Online for (000, 21):", ("000", "21") in online)
    if (len(direct), len(online)) != (57, 38) or ("000", "21") in online:
        raise AssertionError("unexpected counts")


if __name__ == "__main__":
    main()
