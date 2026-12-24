"""Replay the raw and clipped ranking obstructions without a solver."""
from collections import Counter
import json

from CheckCountdownPrefixes import ROOT, SLACK, dec, require, scanner
from CheckCountdownWidth import check_group


def orbit(tick, seed):
    """Small witnesses only. Return distinct values and the first cycle index."""
    path = []
    x = seed
    while x not in path:
        require(len(path) < 64, f"Unresolved orbit from {seed}")
        path.append(x)
        x = tick(x)
    return path, path.index(x)


def context(table, x, memory):
    # State and input on each edge, then state just before zero extension.
    q, history = 0, []
    for b in bin(x)[2:][::-1]:
        history.append((q, int(b)))
        q = table[q, int(b)][0]
    return q, history[-memory:] if memory else []


def check_clipped_13815(tick, table):
    # A single 1 loops at this context. Forced scores 1 and <= 0 imply
    # that the score falls by at least one on every further copy.
    path, mu = orbit(tick, 65552)
    u = path[16]
    require(mu == 20 and u == 4150613, "Expected forced rank one")
    end = context(table, u, 6)
    x = u
    for i in range(1, 5):
        x |= 1 << x.bit_length()
        require(context(table, x, 6) == end, "Changed context on a repeated 1")
        if i == 1:
            require(orbit(tick, x)[1] == 0, "First extension must be periodic")
    require(x == 67065173 and orbit(tick, x)[1] == 4 > SLACK[13815], "Fourth extension")
    print("13815: four copies force zero on 67065173, which enters at tick 4.")


def check_clipped_40374(tick, table):
    # Independently count charge occurrences, using prefixes of integers.
    # The context just before bit i is the state and the previous five cells.
    def inventory(words):
        counts = Counter()
        for x in words:
            q, history = 0, []
            while x:
                b = x % 2
                counts[q, tuple(history[-5:]), b] += 1
                history.append((q, b))
                q = table[q, b][0]
                x //= 2
            counts[q, tuple(history[-5:]), None] += 1
        return counts

    forced = {}
    for seed in (82560, 83200):
        path, mu = orbit(tick, seed)
        require(mu == 17 + SLACK[40374] and seed.bit_length() == 17, "Tight seed")
        for i, y in enumerate(path[:18]):
            require(forced.setdefault(y, 17 - i) == 17 - i, "Conflicting ranks")
    left = [82560, 123840, 123840, 1950, 1950, 47, 47]
    right = [20640, 124800, 124800, 1935, 1935, 94, 94]
    counts = inventory(left)
    require(len(counts) == 39 and counts == inventory(right), "Different charge multisets")
    # Zero labels on the left impose upper bounds only. Every label on
    # the right is positive, so the raw score there is fixed exactly.
    require(all(forced[x] > 0 for x in right), "Right score not pinned")
    upper = sum(forced[x] for x in left)
    exact = sum(forced[x] for x in right)
    require((upper, exact) == (69, 81), "Missing score conflict")
    print(f"40374: identical charge multisets force a total <= {upper} and = {exact}.")


def check(code, record, group, *, seed, at, u, back, block, memory, period, size):
    tick = scanner(code, record)
    table = dec(code, 3)
    n, c = seed.bit_length(), SLACK[code]
    path, mu = orbit(tick, seed)
    require(mu == n + c and at < n, "Not a tight positive rank")
    # For 40374, u joins the slow orbit three ticks before its chosen point.
    branch, entry = orbit(tick, u)
    require(branch[back] == path[at] and entry == mu - at + back, "Wrong join")
    lower = n - at + back
    require(lower == entry - c > 0, "No positive lower bound")

    def extend(x):
        return x + (int(block[::-1], 2) << x.bit_length())

    v = extend(u)
    cycle, start = orbit(tick, v)
    require(start == 0 and len(cycle) == period, "Wrong cycle for extended word")
    require(context(table, u, memory) == context(table, v, memory), "No loop")
    print(f"{code}: tick {at} at {path[at]}, rank {n-at}. "
          f"R({u}) >= {lower}, R({v}) = 0, hence additive R({extend(v)}) <= {-lower}.")

    # A terminal conflict clique transfers to nonnegative additive ranks only
    # with the extra premise that every prefix has a zero completion.
    require(len(group) == size and all(group.values()), "Missing zero witness")
    check_group("terminal", group, 16, tick, lambda i, x: orbit(tick, x)[1] > i + c)
    print(f"{code}: {size} distinct states required with nonnegative charges.")


def main():
    catalog = json.loads((ROOT / "results/small-machine-arithmetic.json").read_text())
    records = {r["code"]: r for r in catalog["machines"]}
    data = json.loads((ROOT / "results/countdown-width.json").read_text())
    groups = {r["code"]: s["groups"]["terminal"] for r in data
              for s in r["snapshots"] if s["width"] == 16}
    check(13815, records[13815], groups[13815], seed=65552, at=16, u=4150613,
          back=0, block="1", memory=6, period=15, size=21)
    check(40374, records[40374], groups[40374], seed=81924, at=15, u=498,
          back=3, block="11", memory=5, period=10, size=22)
    check_clipped_13815(scanner(13815, records[13815]), dec(13815, 3))
    check_clipped_40374(scanner(40374, records[40374]), dec(40374, 3))


if __name__ == "__main__":
    main()
