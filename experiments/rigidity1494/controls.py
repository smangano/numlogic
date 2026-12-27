"""Standalone controls for the rigidity pilot. Run with Python 3, no -O.

    python3 experiments/rigidity1494/controls.py > results/rigidity1494/controls.json

All scanner states start at zero. Rows are indexed by (state, input bit)
and contain (next state, output bit). Graph costs count concrete ticks
inspected, including the first failing edge. Replay each failure from seed
for ticks steps, applying [t, x, y] substitutions from x to y just after
step t. The high half and the message agree across each substitution.
"""

from collections import defaultdict, deque
from functools import lru_cache
import json


def five(jump):
    # lean/SmallMachineFiveArithmetic.lean, exampleMachine. States 2..4
    # represent carries 0..2. The T and U rules differ in one destination.
    return [
        [(1, 0), (4, 0)],
        [(1, 0), (1, 1)],
        [(2, 0), (4 if jump else 3, 1)],
        [(2, 1), (4, 0)],
        [(3, 0), (4, 1)],
    ]


def three(code):
    # lean/SmallMachineSlow.lean, row.
    return [[divmod(code // 6 ** (2 * q + b) % 6, 2) for b in (0, 1)] for q in range(3)]


TABLES = {
    "half": [[(0, 0), (0, 1)]],
    # Delay two positions, then drop one low output as with every scanner.
    "double": [[((q >> 1) + 2 * b, q & 1) for b in (0, 1)] for q in range(4)],
    "U": five(True),
    "T": five(False),
    "29132": three(29132),
    "29127": three(29127),
    "1494": three(1494),
}


def scan(table, x, length, q=0):
    y = 0
    for i in range(length):
        q, bit = table[q][(x >> i) & 1]
        y |= bit << i
    return y, q


def make_tick(table):
    tail = []
    for q in range(len(table)):
        y, r = scan(table, 0, len(table), q)
        assert tuple(table[r][0]) == (r, 0)  # the rest of this tail is silent
        tail.append(y)

    @lru_cache(maxsize=1 << 16)
    def tick(x):
        n = x.bit_length()
        y, q = scan(table, x, n)
        return (y + (tail[q] << n)) >> 1

    return tick


def observations(table, tick, n):
    count = 1 << n
    even = sum(1 << i for i in range(0, n, 2))
    p = [int(bool(x & even)) + 2 * bool(x & (even << 1)) for x in range(count)]
    q = [(scan(table, x, n)[1], scan(table, tick(x), n - 1)[1]) for x in range(count)]
    joint = list(zip(p, q))
    k = len(set(joint))
    # Check the one-bit extension in section 5 independently of the class graph.
    if n > 1:
        for x in range(count):
            low, b = x & ((count >> 1) - 1), x >> (n - 1)
            u = scan(table, low, n - 1)[1]
            v = scan(table, tick(low), n - 2)[1]
            u1, bit = table[u][b]
            assert q[x] == (u1, table[v][bit][0])
            assert p[x] == p[low] | (b << ((n - 1) % 2))
    return {
        "empty": [0] * count,
        "P": p,
        "Q": q,
        "joint": joint,
        "mod": [x % k for x in range(count)],
        "identity": list(range(count)),
    }


def direct(tick, n, ceiling):
    """Walk to repetition or overflow. Reuse previously settled suffixes."""
    reached = {}
    bad = 0
    for x in range(1 << n):
        path = set()
        while x.bit_length() <= ceiling and x not in path and x not in reached:
            path.add(x)
            x = tick(x)
        over = x.bit_length() > ceiling or reached.get(x, False)
        bad += over
        reached.update(dict.fromkeys(path, over))
    if bad:
        return {"overflow_seeds": bad}
    return {
        "overflow_seeds": 0,
        "rows": len(reached),
        "width": max(reached).bit_length(),
        "highs": len({x >> n for x in reached}),
    }


def check(tick, n, ceiling, message):
    """Breadth first closure. A node's incoming edge stores its concrete source."""
    classes = defaultdict(list)
    for x, msg in enumerate(message):
        classes[msg].append(x)

    def vertex(x):
        return x >> n, message[x % (1 << n)]

    parent = {(0, msg): None for msg in classes}
    pending = deque(parent)
    tests = 0
    while pending:
        h, m = pending.popleft()
        for low in classes[m]:
            x = (h << n) + low
            y = tick(x)
            tests += 1
            if y.bit_length() > ceiling:
                chain = [y, x]
                while parent[vertex(chain[-1])] is not None:
                    chain.append(parent[vertex(chain[-1])])
                chain.reverse()
                assert chain[0] < (1 << n) and tick(chain[-2]) == y
                swaps = []
                for i, (a, b) in enumerate(zip(chain, chain[1:-1]), 1):
                    z = tick(a)
                    assert vertex(z) == vertex(b)
                    if z != b:
                        swaps.append([i, z, b])
                return {
                    "messages": len(classes),
                    "checks": tests,
                    "seed": chain[0],
                    "ticks": len(chain) - 1,
                    "substitutions": swaps,
                    "overflow": y,
                }
            if vertex(y) not in parent:
                parent[vertex(y)] = x
                pending.append(vertex(y))
    return {
        "messages": len(classes),
        "checks": tests,
        "vertices": len(parent),
        "highs": len({h for h, m in parent}),
    }


def trial(name, tick, n, c, messages, labels):
    actual = direct(tick, n, c)
    summary = {k: check(tick, n, c, m) for k, m in messages.items()}
    closed = {k for k, v in summary.items() if "vertices" in v}
    if actual["overflow_seeds"]:
        assert not closed
    else:
        assert summary["identity"]["vertices"] == actual["rows"]
        assert summary["identity"]["highs"] == actual["highs"]
    # Test all refinements, including accidental coincidences at small widths.
    for coarse in closed:
        for fine in messages:
            relation = set(zip(messages[fine], messages[coarse]))
            if len(relation) == summary[fine]["messages"]:
                assert fine in closed
                assert summary[fine]["checks"] <= summary[coarse]["checks"]
    if {"P", "Q"}.isdisjoint(closed) and "joint" in closed:
        # A second direct indexing of the product in one integer table.
        states = len(TABLES[name])
        flat = [(p * states + q) * states + r for p, (q, r) in messages["joint"]]
        assert check(tick, n, c, flat) == summary["joint"]
        # Challenge with a smaller, width-specific summary of actual reachability.
        rows = [set() for _ in range(1 << n)]
        for x in range(1 << n):
            while x >> n not in rows[x % (1 << n)]:
                rows[x % (1 << n)].add(x >> n)
                x = tick(x)
        profile = check(tick, n, c, list(map(frozenset, rows)))
        assert profile["checks"] == actual["rows"] and "vertices" in profile
        summary["profile"] = profile
    if name == "half":
        assert len(closed) == len(messages)
    elif name in ("double", "29127"):
        assert not closed
    elif name == "U":
        assert actual["width"] == 2 * n
        x = (1 << n) - 1
        for _ in range(n):
            x = tick(x)
        assert x.bit_length() == 2 * n
    elif name == "1494" and n == 2 and c == 4:
        assert not closed and actual["overflow_seeds"] > 0
    return {
        "machine": name,
        "n": n,
        "ceiling": c,
        "labels": labels,
        "direct": actual,
        "summaries": summary,
    }


def examples():
    f = {k: make_tick(v) for k, v in TABLES.items()}
    assert f["U"](9) == 22 and f["T"](9) == 14
    x = 27
    for _ in range(36):
        x = f["T"](x)
    assert x == 1079
    for x in range(1 << 10):
        assert f["half"](x) == x >> 1 and f["double"](x) == 2 * x
        assert f["T"](x) == ((3 * x + 1) // 2 if x % 2 else x // 2)
        # Independent cell and Gray-code formulas, SmallMachineUCell and GrayRule.
        assert f["U"](x) == (x >> 1 if x % 2 == 0 else (x >> 1) ^ ((x << 1) & ~x))
        trailing = (x + 1) & -(x + 1)
        assert f["29132"](x) == x ^ (x >> 1) ^ (2 * trailing - 1)
    assert len({f["29127"](x) for x in range(1 << 10)}) == 1 << 10
    for name, path in [
        ("29132", [7, 11, 9, 14, 8, 13, 8]),
        ("29132", [15, 23]),
        ("1494", [2, 7, 14, 29, 5, 1, 3, 0]),
    ]:
        assert all(f[name](x) == y for x, y in zip(path, path[1:]))
    for name in ("29127", "29132"):
        x, y = 7, 8
        for _ in range(4):
            x, y = f[name](x), f[name](y)
        assert (x == y == 8) if name == "29132" else (x != y)


def main():
    if not __debug__:
        raise SystemExit("Re-run without -O to enable checks")
    examples()
    cases = []
    for name, table in TABLES.items():
        tick = make_tick(table)
        for n in range(1, 7 if name == "1494" else 11):
            messages = observations(table, tick, n)
            limits = {2 * n: ["2n"]}
            if name == "1494":
                # Compare the retired hypothesis and both revised ceilings.
                tight = direct(tick, n, 2 * n + 1)["width"]
                limits[2 * n + 1] = ["2n+1"]
                limits.setdefault(tight, []).append("tight")
            for c, labels in limits.items():
                cases.append(trial(name, tick, n, c, messages, labels))
    print('{"tables":', json.dumps(TABLES), ', "cases": [')
    print(",\n".join(json.dumps(case) for case in cases))
    print("]}")


if __name__ == "__main__":
    main()
