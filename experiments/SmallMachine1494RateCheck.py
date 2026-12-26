"""Five small controls for the random-map proposal. See notes/1494-period-rates.md.

Only the original edges come from machine 1494. The two switches below
are artificial controls, never inputs to an integer census.
"""
from collections import Counter
from fractions import Fraction
from math import prod

from SmallMachine1494BoundaryB import problem
from SmallMachine1494PeriodicCuts import strips


def one_lap(maps):
    paths = maps[0].copy()
    for f in maps[1:]:
        paths = {x: f[y] for x, y in paths.items() if y in f}
    return paths


def periods(ret):
    """Cycle lengths of a partial function, counted once each, in laps."""
    left = ret.copy()
    sizes = []
    while left:
        x = next(iter(left))
        path = {}
        while x in left:
            path[x] = len(path)
            x = left.pop(x)
        if x in path:
            sizes.append(len(path) - path[x])
    return sorted(sizes)


def switch_check(maps):
    """Switch targets within a phase, leaving degrees and start sets intact."""
    degrees = [(set(f), Counter(f.values())) for f in maps]
    start = set(one_lap(maps))
    changed = [f.copy() for f in maps]
    for phase, x, y, expected in [
        (0, 0x8b07eeded559, 0x8b07eecfe6f5, []),
        (23, 0x3aefec9c244a, 0x3a0246b2573e, [2]),
    ]:
        f = changed[phase]
        assert x % 2 == y % 2 and f[x] != f[y]
        f[x], f[y] = f[y], f[x]
        assert [(set(g), Counter(g.values())) for g in changed] == degrees
        ret = one_lap(changed)
        assert set(ret) == start and periods(ret) == expected
        if expected:
            a, b = 0x8b07eeded559, 0x8b07eecfe6f5
            assert ret[a] == b and ret[b] == a


def main():
    trace = [divmod(code, 2) for _, code in problem()]
    print("height  live0  lap_starts  cycles_in_laps  uniform_E1  degree_E1")
    checked = []
    for h, edges in strips(trace, 51):
        if h < 47:
            continue
        live = [{x for x, *_ in layer} for layer in edges]
        maps = [{x: y for x, y, s, _ in layer if s == 0} for layer in edges]
        q = prod(Fraction(len(f), len(v)) for f, v in zip(maps, live))
        qd = prod(Fraction(sum(y in g for y in f.values()), len(f)) if f else 0
                  for f, g in zip(maps, maps[1:] + maps[:1]))
        ret = one_lap(maps)
        sizes = periods(ret)
        print(h, len(live[0]), len(ret), sizes, f"{float(q):.8f}", f"{float(qd):.8f}")
        assert sizes == ([1] if h in (48, 51) else [])
        if h == 48:
            assert len(live[0]) == 407 and len(ret) == 11
            switch_check(maps)
        checked.append(h)
    assert checked == list(range(47, 52))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable verification")
    main()
