"""Run from orbit-lab with python3 -B -m tools.profile_historical."""

import platform
from pathlib import Path
from statistics import median
from timeit import repeat

from orbitlab import Rule, analyze
from orbitlab.historical_sweep import misses


def direct(x):
    """Pair 5638 A as direct arithmetic, for timing the cost of interpretation."""
    if x & 1:
        return (x << 6) & ((x >> 1) << 2)
    return (5 | (x | 3)) | ((x >> 6) + (x ^ 7))


def bounded(step, seed):
    value = seed
    for _ in range(32):
        value = step(value)
        if value < seed:
            return False
    return True


def repeats(step, seed):
    value = seed
    seen = {seed: 0}
    for tick in range(1, 33):
        value = step(value)
        if value < seed:
            return False
        if value in seen:
            return True
        seen[value] = tick
    return True


def prefix(step, seed):
    states = [seed]
    seen = {seed: 0}
    for tick in range(1, 33):
        value = step(states[-1])
        states.append(value)
        if value < seed or value in seen:
            break
        seen[value] = tick
    return tuple(states)[-1] >= seed


def main():
    path = Path(__file__).resolve().parents[1] / "examples" / "5638.json"
    rule = Rule.from_json(path.read_text(encoding="utf-8"))
    step = rule.step
    seeds = range(2, 4096)
    reference = [x for x in seeds if bounded(direct, x)]
    assert len(reference) == 364
    assert all(analyze(step, x, 32).answer != "unknown" for x in seeds)
    print(f"Python {platform.python_version()} {platform.machine()}, pair 5638 A, "
          f"{len(seeds)} seeds, {len(reference)} misses, median of five sweeps")
    for label, sweep in [
        ("direct arithmetic", lambda: [x for x in seeds if bounded(direct, x)]),
        ("Rule.step", lambda: [x for x in seeds if bounded(step, x)]),
        ("Rule.step + repeat detection", lambda: [x for x in seeds if repeats(step, x)]),
        ("also retain prefix", lambda: [x for x in seeds if prefix(step, x)]),
        ("M02 analyze", lambda: [x for x in seeds if analyze(step, x, 32).answer == "no"]),
        ("M05 bounded sweep", lambda: list(misses(rule.expr, seeds))),
    ]:
        assert sweep() == reference, label
        ms = 1000 * median(repeat(sweep, number=1, repeat=5))
        print(f"{label:32} {ms:6.2f} ms")


if __name__ == "__main__":
    main()
