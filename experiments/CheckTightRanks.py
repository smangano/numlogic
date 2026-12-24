"""Replay two forced rank drops on extensions of low-first words. No synthesis."""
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
    return q, history[-memory:]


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


if __name__ == "__main__":
    main()
