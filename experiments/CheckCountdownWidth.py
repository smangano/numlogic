"""Verify the width profile independently of the generator and its heuristics."""
import argparse
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path

from CheckCountdownPrefixes import ROOT, require, scanner

DATA = ROOT / "results" / "countdown-width.json"
TABLES = {14252: 1, 9450: 1, 23649: 4, 13815: 3, 40374: 4}
# Published claims in order of increasing width, starting at six.
# Terminal, at marker, live, mixed, exact chromatic number at half width.
CONTROL = [(2, 1, 2, 2, 2)] * 6
CLAIMS = {
    14252: CONTROL,
    9450: CONTROL,
    23649: [(4, 2, 4, 5, 1), (10, 5, 6, 10, 2), (14, 7, 9, 14, 3),
            (15, 9, 15, 17, 3), (15, 10, 16, 18, 5)],
    13815: [(15, 5, 12, 16, 3), (21, 8, 14, 21, 3), (21, 8, 15, 24, 4),
            (21, 9, 15, 24, 4), (21, 10, 17, 24, 7), (21, 10, 17, 24, 6)],
    40374: [(3, 3, 4, 5, 2), (11, 7, 10, 12, 3), (18, 8, 17, 21, 4),
            (20, 11, 21, 28, 4), (21, 11, 25, 35, 5), (22, 11, 25, 35, 5)],
}


def can_color(neighbors, clique, k):
    """Exhaustive k-colorability check only where the two bounds differ."""
    assigned = {v: i for i, v in enumerate(clique)}

    def visit():
        if len(assigned) == len(neighbors):
            return True
        # Try every color avoiding already assigned neighbors. Color names
        # on a clique can be fixed by permuting any proposed solution.
        v = max((x for x in range(len(neighbors)) if x not in assigned),
                key=lambda x: (len(neighbors[x] & assigned.keys()), len(neighbors[x])))
        forbidden = {assigned[u] for u in neighbors[v] if u in assigned}
        for c in range(k):
            if c not in forbidden:
                assigned[v] = c
                if visit():
                    return True
                del assigned[v]
        return False

    return visit()


def check_half(n, half, upper, late):
    """Rebuild the entire finite graph, including low words never seen."""
    i = n // 2
    size = 1 << i
    edges = [set() for _ in range(size)]
    for high, positive in upper.items():
        negative = {low for low in range(size) if late(i, (high << i) + low)}
        require(positive.isdisjoint(negative), "Inconsistent labels")
        for a in positive:
            for b in negative:
                edges[a].add(b)
                edges[b].add(a)
    clique, colors = half["clique"], half["coloring"]
    require(len(colors) == size and all(type(c) is int and c >= 0 for c in colors), "Colors")
    require(all(colors[u] != colors[v] for u in range(size) for v in edges[u]), "Color conflict")
    require(all(type(u) is int and 0 <= u < size for u in clique), "Vertex range")
    require(all(v in edges[u] for u, v in combinations(clique, 2)), "Not a clique")
    k = len(set(colors))
    if k > len(clique):
        require(not can_color(edges, clique, k-1), "Upper bound is not optimal")
    return k


def check_group(name, group, n, tick, late):
    """Recover forced endings from real orbits, then replay each distinction."""
    ends = {}
    for p, seeds in group.items():
        require(p.count("#") == 1 and set(p) <= set("01#"), "Prefix")
        i = p.index("#")
        require({"terminal": i == 0, "marker": i > 0 and p.endswith("#"),
                 "live": i > 0, "mixed": True}[name], "Wrong group")
        ends[p] = []
        for x in seeds:
            require(type(x) is int and 0 < x < (1 << n) and i <= x.bit_length(), "Seed")
            for _ in range(x.bit_length() - i):
                x = tick(x)
            bits = "".join(str(x >> k & 1) for k in range(max(i, x.bit_length())))
            w = bits[:i] + "#" + bits[i:]
            require(w.startswith(p), "Positive prefix")
            ends[p].append(w[len(p):])

    def clash(a, b):
        for s in ends[a]:
            lo, hi = (b+s).split("#")
            if hi and hi[-1] != "1":
                continue
            if late(len(lo), int((lo+hi)[::-1] or "0", 2)):
                return True
        return False

    for u, v in combinations(group, 2):
        require(clash(u, v) or clash(v, u), f"No distinction for {u}, {v}")
    return len(group)


def check_table(row, record):
    code = row["code"]
    slack = TABLES[code]
    require(row["slack"] == slack, "Slack")
    tick = scanner(code, record)

    @lru_cache(None)
    def repeat(x):
        path = []
        while x not in path:
            require(len(path) < 256, "Unresolved orbit")
            path.append(x)
            x = tick(x)
        j = path.index(x)
        return j, len(path) - j

    def late(i, y):
        return repeat(y)[0] > i + slack

    widths = list(range(6, 15 if code == 23649 else 17, 2))
    require([s["width"] for s in row["snapshots"]] == widths, "Checkpoints")
    for s, claim in zip(row["snapshots"], CLAIMS[code], strict=True):
        n = s["width"]
        i = n // 2
        upper = {}
        for seed in range(1, 1 << n):
            x = seed
            for left in range(seed.bit_length(), 0, -1):
                if left == i:
                    upper.setdefault(x >> i, set()).add(x % (1 << i))
                x = tick(x)
            require(not late(0, x), f"Failed deadline for {seed}")
        k = check_half(n, s["half"], upper, late)
        sizes = [check_group(name, s["groups"][name], n, tick, late)
                 for name in ("terminal", "marker", "live", "mixed")]
        require((*sizes, k) == claim, f"{code} at {n}: bounds differ from published profile")
        print(code, n, *sizes, k)
    if code == 23649:
        fail = row["failure"]
        require(fail["seed"] == 17184, "Expected control failure")
        for x in range(1 << widths[-1], fail["seed"]):
            require(not late(x.bit_length(), x), f"Earlier control failure at {x}")
        y = fail["seed"]
        for _ in range(y.bit_length()):
            y = tick(y)
        require(y == fail["endpoint"] and repeat(y) == (fail["extra"], fail["period"])
                and late(0, y), "Control failure not reproduced")
        print("Verified control failure", fail)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("json", nargs="?", type=Path, default=DATA)
    data = json.loads(parser.parse_args().json.read_text())
    require([r["code"] for r in data] == list(TABLES), "Missing or duplicate scanner")
    catalogue = json.loads((ROOT / "results" / "small-machine-arithmetic.json").read_text())
    records = {m["code"]: m for m in catalogue["machines"]}
    print("code width terminal marker live mixed halfway")
    for row in data:
        check_table(row, records[row["code"]])


if __name__ == "__main__":
    main()
