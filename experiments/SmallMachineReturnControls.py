"""Conditional fixed-point controls. See notes/scanner-self-returns.md.

Run with no arguments to check and summarize the saved CSV. With --build AUDIT,
run SmallMachine1494CutAudit.cpp and write the checked CSV to stdout instead.
"""
import argparse
import csv
from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from pathlib import Path
import subprocess
import sys
from typing import NamedTuple

import SmallMachine11286Boundary as reset
from SmallMachine1494BoundaryB import problem
from SmallMachine1494LapModels import read_levels
from SmallMachine1494PeriodicCuts import ROOT, inputs, interface, strips
from SmallMachine1494RateCheck import one_lap

RESULTS = ROOT / "results"


class Row(NamedTuple):
    boundary: str
    height: int
    phase: int
    live: int
    s1: int       # size of domain S
    u1: int       # size of image I
    overlap: int  # |S intersect I|
    s2: int       # starts with two successful laps
    fixed: int


def ratio(x, n):
    return Fraction(x, n) if n else Fraction(0)


def means(row):
    return ratio(row.overlap, row.u1), ratio(row.s2, row.s1)


def counts(ret):
    image = set(ret.values())
    return (len(ret), len(image), len(ret.keys() & image),
            sum(y in ret for y in ret.values()), sum(ret[x] == x for x in ret))


def check_shuffles():
    # All partial returns on three labelled vertices, including the empty map.
    for values in product(range(-1, 3), repeat=3):
        r = {x: y for x, y in enumerate(values) if y >= 0}
        row = Row("tiny", 1, 0, 3, *counts(r))
        image = sorted(set(r.values()))
        labels = []
        for order in permutations(image):
            perm = dict(zip(image, order))
            labels.append(sum(perm[y] == x for x, y in r.items()))
        slots = [sum(x == y for x, y in zip(r, perm)) for perm in permutations(r.values())]
        assert means(row) == (Fraction(sum(labels), len(labels)), Fraction(sum(slots), len(slots)))


def cases():
    cycles = inputs()
    for name, source, depth in (("B", "C02", 48), ("C01", "C01", 37)):
        high, trace = interface(cycles[source], depth)
        if name == "B":
            assert list(zip(high, (2*q+b for q, b in trace))) == problem()
        schedule = list(zip(high, trace))
        assert all(schedule != schedule[:p]*(24//p) for p in (1, 2, 3, 4, 6, 8, 12))
        yield name, 1494, trace, 120
    flat = reset.table(11286)
    high = reset.cycle(flat, 138, 8)
    yield "138", 11286, [(0, b) for b in reset.driver(flat, high)], 45


def build(audit):
    for name, machine, trace, limit in cases():
        codes = " ".join(str(2*q+b) for q, b in trace)
        run = subprocess.run([audit, "--returns"], text=True, capture_output=True, check=True,
                             input=f"{machine} {len(trace)} {limit} {codes}\n")
        for line in run.stdout.splitlines():
            code, *fields = map(int, line.split())
            assert code == machine
            yield Row(name, *fields)


def explicit(machine, trace, limit):
    # Literal low words in Python, including the state and emission at the bottom.
    flat = reset.table(machine)
    table = [flat[i:i+2] for i in (0, 2, 4)]
    for h, edges in strips(trace, limit, table):
        maps = [{x: y for x, y, s, _ in layer if s == 0} for layer in edges]
        for t, layer in enumerate(edges):
            r = one_lap(maps[t:] + maps[:t])
            yield (h, t), (len({x for x, *_ in layer}), *counts(r))


def witnesses():
    # Replay the nine period-eight extensions from Claude's tree.py 11286 138 8.
    flat = reset.table(11286)
    high = reset.cycle(flat, 138, 8)
    found = Counter()
    for seed in (35545, 2274912, 145594370, 2329521260, 37272338875,
                 4770859541468, 76333752658045, 4885336390188373, 4885360170464175):
        h = seed.bit_length() - high[0].bit_length()
        rows = reset.cycle(flat, seed, 8)
        assert tuple(x >> h for x in rows) == high
        assert all(reset.scan(flat, x, h)[0] == 0 for x in rows)
        found[h] += 1
    return found


def check(rows, levels):
    check_shuffles()
    hits = witnesses()
    expected = []
    for name, machine, trace, limit in cases():
        part = [r for r in rows if r.boundary == name]
        expected.extend((name, h, t) for h in range(1, limit+1) for t in range(len(trace)))
        small = 20 if machine == 11286 else 62
        direct = dict(explicit(machine, trace, small))
        assert len(direct) == small*len(trace)
        for r in part:
            if r.height <= small:
                assert r[3:] == direct[r.height, r.phase]
            assert 0 <= r.fixed <= r.overlap <= r.u1 <= r.s1 <= r.live
            assert r.overlap <= r.s2 <= r.s1 and bool(r.u1) == bool(r.s1)
            assert bool(r.s2) == bool(r.overlap)
            if name == "138":
                assert r.fixed == hits[r.height]
                assert r.s1 == r.u1 and r.s2 == r.overlap  # bijective tick
            elif name == "C01":
                assert r.fixed == (r.height == 37)
            else:
                ref = levels[r.height-1]
                assert r.live == ref.phases[r.phase].n and r.fixed == ref.c1
                if r.phase == 0:
                    assert (r.s1, r.u1, r.s2) == (ref.starts[0], ref.images[0], ref.starts[1])
                    assert ref.images[1] <= r.overlap <= min(r.u1, r.s2)
    assert [r[:3] for r in rows] == expected


def report(label, rows):
    zero = [r for r in rows if r.phase == 0]
    totals = [sum(col) for col in zip(*(r[3:] for r in zero))]
    print(f"{label}: live S I overlap S2 fixed", *totals)
    by_phase = [[Fraction(0), Fraction(0)] for _ in range(max(r.phase for r in rows)+1)]
    for r in rows:
        for j, value in enumerate(means(r)):
            by_phase[r.phase][j] += value
    for model, phase in zip(("endpoint labels", "slots"), zip(*by_phase)):
        print(f"  {model}: {float(phase[0]):.6f}  range {float(min(phase)):.6f}..{float(max(phase)):.6f}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, metavar="AUDIT")
    args = parser.parse_args()
    if not __debug__:
        parser.error("enable Python assertions")
    levels = list(read_levels(RESULTS / "1494-laps.log.txt", RESULTS / "1494-boundary-b.log.txt"))
    if args.build:
        rows = list(build(args.build.resolve()))
        check(rows, levels)
        writer = csv.writer(sys.stdout, lineterminator="\n")
        writer.writerow(Row._fields)
        writer.writerows(rows)
        return
    with (RESULTS / "scanner-self-returns.csv").open() as f:
        reader = csv.reader(f)
        assert tuple(next(reader)) == Row._fields
        rows = [Row(name, *map(int, rest)) for name, *rest in reader]
    check(rows, levels)
    for name, _, _, limit in cases():
        part = [r for r in rows if r.boundary == name]
        report(f"{name} 1-{limit}", part)
        if name == "138":
            report("138 through 44", [r for r in part if r.height < 45])
        else:
            source = 48 if name == "B" else 37
            report(f"{name} without {source}", [r for r in part if r.height != source])
    report("B overlap check 20-62", [r for r in rows if r.boundary == "B" and 20 <= r.height <= 62])
    for lo in (48, 63):
        part = levels[lo-1:]
        mean = sum(ratio(r.starts[1], r.starts[0]) for r in part)
        print(f"B {lo}-170 slots only: {sum(r.c1 for r in part)} vs {float(mean):.6f}")


if __name__ == "__main__":
    main()
