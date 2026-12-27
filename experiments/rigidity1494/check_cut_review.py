"""Reproduce the checks of Claude's every-cut review (160969d).

A cut k can differ from the starting width N. These are conflict counts,
not a search for optimal closed sets. The reverse-order check below reads
the *exact* sets and uses exact pairs instead of XOR fingerprints.
"""

from itertools import combinations

import conflicts
from machine import tick


def conflict_graph(rows, k, ceiling):
    highs = sorted({x >> k for x in rows})
    groups = conflicts.group_lows(k, ceiling, rows, highs)
    graph, _, edges = conflicts.graph(groups)
    ids = {low: j for j, block in enumerate(groups.values()) for low in block}
    return graph, edges, ids


def check_conflicts():
    expected = {11: {12: 148, 13: 318}, 12: {12: 164, 13: 648}}
    for n in range(9, 15):
        rows = conflicts.reach(n)
        counts = {}
        for k in range(1, 14):
            _, edges, _ = conflict_graph(rows, k, 2 * n + 1)
            if edges:
                counts[k] = edges
        assert counts == expected.get(n, {})
        print("N", n, "nonempty cuts and edge counts", counts)

    rows = conflicts.reach(14)
    clique = [28, 344, 126, 197, 77, 136, 469, 380, 384, 356]
    g, _, ids = conflict_graph(rows, 9, 19)
    assert all(ids[b] in g[ids[a]] for a, b in combinations(clique, 2))
    print("N 14, ceiling 19, cut 9: all 45 conflicts checked")


def check_reverse():
    rows = set()
    for n, expected in [(14, 55), (16, 123), (18, 219), (20, 349)]:
        for x in range(1 << n):
            while x not in rows:
                assert x.bit_length() <= 2 * n + 1
                rows.add(x)
                x = tick(x)
        # Bottom up for a high-to-low reader. At a boundary with k bits
        # unread, a prefix has one residual for each possible next bit.
        ids = dict.fromkeys(rows, 1)
        counts = []
        for k in range(1, 2 * n + 2):
            names = {}
            ids = {
                h: names.setdefault((ids.get(2 * h, 0), ids.get(2 * h + 1, 0)), len(names) + 1)
                for h in {x >> 1 for x in ids}
            }
            counts.append(len(names) + (len(ids) < 1 << (2 * n + 1 - k)))
        assert max(counts) == expected
        print("N", n, "reverse peak", expected, "low bits unread", counts.index(expected) + 1)


if __name__ == "__main__":
    check_conflicts()
    check_reverse()
