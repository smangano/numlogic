"""Conflict graph certificates for 1494. Python 3.10+, standard library.

Run this script to print the JSON. Use --check path.json to verify certificates
without a clique or coloring search. For each n, keep the low cut at n. Use all
starts below 2**n and either the exact peak bit length or a 2*n+1 bit ceiling.

Each row in the JSON is one width and ceiling. 'incidences' counts a low pair
once per witnessing high word, 'edges' once total. For each clique edge,
'witnesses' gives [seed, ticks_to_reached, H, reached_L, other_L, ticks_to_exit].
The second path starts at (H << n) + other_L. The first path is a real orbit,
and the second path forces exclusion from any closed safe set.

'group_colors' lists colors for distinct (reached mask, overflow mask) groups,
ordered by the smallest low word in each group. Coloring certifies optimality
of the clique bound on this graph. It does not imply inductive closure.
"""

import argparse
import json
from collections import defaultdict
from functools import cache
from itertools import combinations
from pathlib import Path


# Digit 2*q+b specifies (next state, emitted bit).
TABLE = tuple(divmod(1494 // (6**i) % 6, 2) for i in range(6))


@cache
def tick(x):
    q = out = i = 0
    while x or q:
        q, e = TABLE[2 * q + (x & 1)]
        out |= e << i
        i += 1
        x >>= 1
    return out >> 1


def reach(n):
    """Store one path to each visited integer, including the seed at time zero."""
    rows = {}
    for seed in range(1 << n):
        x, delay = seed, 0
        while x not in rows:
            if x.bit_length() > 2 * n + 1:
                raise ValueError(f"actual overflow for n={n}, seed={seed}, time={delay}")
            rows[x] = (seed, delay)
            x = tick(x)
            delay += 1
    return rows


def escapes(x, ceiling, memo):
    """A repeated in-range state never exits. A cached outcome applies to its path."""
    path = set()
    while x.bit_length() <= ceiling and x not in memo and x not in path:
        path.add(x)
        x = tick(x)
    over = x.bit_length() > ceiling or memo.get(x, False)
    for y in path:
        memo[y] = over
    return over


def group_lows(n, ceiling, rows, high):
    """Only high parts with a reached row can witness a two-path conflict."""
    memo = dict.fromkeys(rows, False)
    groups = defaultdict(list)
    for low in range(1 << n):
        reached = over = 0
        for i, h in enumerate(high):
            x = (h << n) + low
            if x in rows:
                reached |= 1 << i
            elif escapes(x, ceiling, memo):
                over |= 1 << i
        groups[reached, over].append(low)
    return groups


def graph(groups):
    """All lows of a group have identical neighbors and no edges between them."""
    masks = list(groups)
    adj = [set() for _ in masks]
    incidences = edges = 0
    for i, j in combinations(range(len(masks)), 2):
        a, b = masks[i]
        r, s = masks[j]
        count = ((a & s) | (r & b)).bit_count()
        if count:
            adj[i].add(j)
            adj[j].add(i)
            weight = len(groups[masks[i]]) * len(groups[masks[j]])
            edges += weight
            incidences += weight * count
    return adj, incidences, edges


def maximum_clique(adj):
    best = []

    def expand(chosen, candidates):
        nonlocal best
        if len(chosen) > len(best):
            best = chosen
        while len(chosen) + len(candidates) > len(best):
            v = max(candidates, key=lambda i: (len(candidates & adj[i]), -i))
            candidates.remove(v)
            expand(chosen + [v], candidates & adj[v])

    expand([], set(range(len(adj))))
    return best


def coloring(adj, clique):
    """Color in saturation order, backtracking if all clique colors are used."""
    colors = {v: i for i, v in enumerate(clique)}

    def extend():
        if len(colors) == len(adj):
            return True
        used = {
            i: {colors[j] for j in adj[i] if j in colors}
            for i in range(len(adj))
            if i not in colors
        }
        v = max(used, key=lambda i: (len(used[i]), len(adj[i]), -i))
        for c in range(len(clique)):
            if c not in used[v]:
                colors[v] = c
                if extend():
                    return True
                del colors[v]
        return False

    if not extend():
        raise ValueError("clique bound does not match chromatic number")
    renumber = {}
    return [renumber.setdefault(colors[i], len(renumber)) for i in range(len(adj))]


def witness(n, ceiling, rows, high, lo, other):
    """Exhibit the two concrete paths, allowing either orientation of the edge."""
    for reached, forbidden in [(lo, other), (other, lo)]:
        for h in high:
            x = (h << n) + reached
            if x not in rows:
                continue
            y = (h << n) + forbidden
            seen = set()
            while y not in seen:
                if y.bit_length() > ceiling:
                    seed, delay = rows[x]
                    return [seed, delay, h, reached, forbidden, len(seen)]
                seen.add(y)
                y = tick(y)
    raise ValueError(f"missing clique edge at {n=}, {ceiling=}, {lo=}, {other=}")


def cell(n, kind, supplied=None):
    """Generate or verify one result, and return the per-low coloring."""
    if kind not in ("tight", "uniform") or not 1 <= n <= 14:
        raise ValueError("expected tight or uniform and width 1 through 14")
    rows = reach(n)
    ceiling = max(rows).bit_length() if kind == "tight" else 2 * n + 1
    high = sorted({x >> n for x in rows})
    groups = group_lows(n, ceiling, rows, high)
    profiles = {a for a, b in groups}
    adj, incidences, edges = graph(groups)
    if supplied is None:
        clique = maximum_clique(adj)
        first = [lows[0] for lows in groups.values()]
        lows = sorted(first[i] for i in clique)
        colors = coloring(adj, clique)
    else:
        lows = supplied["clique_lows"]
        colors = supplied["group_colors"]

    # The coloring happens to match clique size in all 28 pilot cells.
    # The verifier uses only proper coloring and concrete two-path witnesses.
    if (
        not lows
        or any(type(x) is not int or not 0 <= x < (1 << n) for x in lows)
        or lows != sorted(set(lows))
        or len(colors) != len(groups)
        or any(type(c) is not int for c in colors)
        or set(colors) != set(range(len(lows)))
        or any(colors[i] == colors[j] for i in range(len(adj)) for j in adj[i])
    ):
        raise ValueError(f"invalid clique/coloring at {n=}, {kind=}")
    paths = [witness(n, ceiling, rows, high, i, j) for i, j in combinations(lows, 2)]
    result = dict(
        n=n,
        kind=kind,
        ceiling=ceiling,
        reached_rows=len(rows),
        high_halves=high,
        profiles=len(profiles),
        accepted_pairs=sum(a.bit_count() for a in profiles),
        incidences=incidences,
        edges=edges,
        groups=len(groups),
        clique_size=len(lows),
        clique_lows=lows,
        witnesses=paths,
        colors=len(set(colors)),
        group_colors=colors,
    )
    if supplied is not None and result != supplied:
        raise ValueError(f"certificate mismatch at {n=}, {kind=}")
    per_low = [None] * (1 << n)
    for words, color in zip(groups.values(), colors):
        for x in words:
            per_low[x] = color
    return result, tuple(per_low)


def per_low_colors(n, kind):
    """Return the 0-based colors in low word order for 'tight' or 'uniform'."""
    return cell(n, kind)[1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", type=Path, help="verify a saved JSON certificate")
    args = parser.parse_args()
    tests = [(n, k) for n in range(1, 15) for k in ("tight", "uniform")]
    if args.check:
        results = json.loads(args.check.read_text())
        if not isinstance(results, list) or not all(isinstance(r, dict) for r in results):
            raise ValueError("expected a list of certificate records")
        for (n, kind), row in zip(tests, results, strict=True):
            cell(n, kind, row)
        print(f"Verified {len(tests)} clique and coloring certificates.")
    else:
        results = [cell(n, kind)[0] for n, kind in tests]
        print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
