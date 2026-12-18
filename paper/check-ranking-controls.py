"""Check the first misses in ranking-controls.md using Claude's four maps."""

from math import lcm
from pathlib import Path
from runpy import run_path


def missed(x, y, moduli):
    """A return is outside the test. Each comparison comes in both directions."""
    a, b = x.bit_length(), y.bit_length()
    if a == b:
        return False  # a return or covered by one of the numerical comparisons
    return all(a % d == b % d for d in moduli)


def check(name, step, moduli, limit):
    depth = lcm(*moduli)
    period = 1 << depth
    count = 0
    for x in range(1, limit + 1):
        y = x
        for tick in range(1, depth + 1):
            y = step(y)
            actual = missed(x, y, moduli)
            expected = tick == depth and (
                x % period == 0
                or (name == "machine U" and (x + 1) % period == 0)
                or (name == "decoy V" and x % 2 == 1)
            )
            if actual != expected:
                raise AssertionError((name, moduli, x, tick, y, actual, expected))
            count += actual
    return count


if __name__ == "__main__":
    root = Path(__file__).resolve().parents[1]
    source = run_path(str(root / "claude/review/checks/window_graph.py"))
    maps = {name: step for name, step, _ in source["MACHINES"]}
    names = ("Collatz plus", "Collatz minus", "machine U", "decoy V")
    print("depth", "seeds", *names, sep="\t")
    for moduli, limit in (((2, 3), 64), ((2, 3), 4096), ((4, 3), 4096)):
        counts = [check(name, maps[name], moduli, limit) for name in names]
        print(lcm(*moduli), limit, *counts, sep="\t")
