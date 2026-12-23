"""Exact 12–16-bit synchronization diagnostic for 13814. No orbit deadline.

Run from the repository root with Python 3.10+. With --csv DIR also
export the individual seeds, block removals and pre-entry snapshots.
"""
import argparse
import csv
import json
import sys
from collections import Counter
from contextlib import ExitStack
from functools import cache
from pathlib import Path
from statistics import median
from typing import NamedTuple

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "orbit-evolution-lab"))
from oel.scanner import table, tick

ROWS = table([[1, 0], [2, 0], [2, 1], [1, 1], [2, 0], [0, 1]])
# SmallMachine13814Grammar.lean, with the first phase at residue 29 mod 32.
P = (29, 10, 23, 9, 20, 27)
V = (23, 9, 21, 26, 29, 11)
W = (15, 21, 27, 29, 11, 23)
LONG = (3, 5, 11, 13, 3, 3)
Q = (0, 1, 0, 1, 1, 1)
OFFSETS = (18, 12, 6, 1)
LAGS = (1, 2, 3)


@cache
def F(x):
    return tick(ROWS, x)


def check_rows():
    """After each block, the next output is independent of the next bit."""
    for row, shift in [(P, 0), (V, 2), (W, 3)]:
        for i, digit in enumerate(row):
            state = 0 if row == P else Q[i]
            raw = 0
            for j in range(5):
                state, out = ROWS[2 * state + ((digit >> j) & 1)]
                raw += out << j
            assert state == Q[(i + shift) % 6]
            assert ROWS[2 * state][1] == ROWS[2 * state + 1][1] == state
            assert (raw + 32 * state) // 2 == row[(i + 1) % 6]


class Cut(NamedTuple):
    time: int
    block: str
    phase: int
    u: int


def path(seed):
    """Find entry without inspecting the grammar or assuming a period."""
    times = {}
    x = seed
    while x not in times:
        times[x] = len(times)
        x = F(x)
    return list(times), times[x]


@cache
def parse(x):
    """Greedy low-first parse, retaining each intermediate cut."""
    if x % 32 not in P:
        return ()
    i, u = P.index(x % 32), x // 32
    parts = [("P", i, u)]
    while u % 32 in (V[i], W[i]):
        label, shift = ("V", 2) if u % 32 == V[i] else ("W", 3)
        i, u = (i + shift) % 6, u // 32
        parts.append((label, i, u))
    return tuple(parts)


def inspect(seed):
    values, entry = path(seed)
    cycle = values[entry:]
    if len(cycle) == 2:
        assert set(cycle) == {0, 1} and all(not parse(x) for x in values)
        return values, entry, []
    assert len(cycle) == 6, (seed, cycle)
    cuts = []
    prev = ()
    # Check all transient edges plus a full cycle, including the wrap.
    for t, x in enumerate(values + [cycle[0]]):
        parts = parse(x)
        if prev:
            assert len(parts) >= len(prev)
            for (label, phase, u), (now, i, v) in zip(prev, parts):
                assert (now, i) == (label, (phase + 1) % 6)
                assert v == F(u ^ Q[phase])
        if parts:
            _, i, u = parts[-1]
            assert (u in (0, 1, LONG[i])) == (t >= entry)
        if len(parts) > len(prev):
            assert t <= entry
            cuts.extend(Cut(t, *part) for part in parts[len(prev):])
        prev = parts
    assert cuts and len(cuts) == len(parse(cycle[0]))
    return values, entry, cuts


def blocks(x):
    """Low-first base-32 digits. Each digit is printed high bit first."""
    return " ".join(f"{(x >> p) & 31:05b}" for p in range(0, max(x.bit_length(), 1), 5))


def compare(u, v):
    return "down" if v < u else "up" if v > u else "equal"


class Stats:
    def __init__(self):
        self.seeds = Counter(two_cycle=0)
        self.times = {"first": [], "after_first": [], "after_last": [], "entry": []}
        self.maxima = {}
        self.offsets = {d: Counter() for d in OFFSETS}
        self.lags = {d: Counter(bits_down=0, bits_equal=0, bits_up=0,
                                value_down=0, value_equal=0, value_up=0) for d in LAGS}
        self.states = {d: {} for d in LAGS}

    def record(self, key, value, seed):
        if key not in self.maxima or value > self.maxima[key]["value"]:
            self.maxima[key] = {"value": value, "seed": seed}

    def add(self, values, entry, cuts):
        seed = values[0]
        s = self.seeds
        s["total"] += 1
        if not cuts:
            s["two_cycle"] += 1
            return
        s["six_cycle"] += 1
        first = cuts[0].time
        s["already_on_cycle"] += entry == 0
        s["base_at_start"] += first == 0
        s["first_beyond_input_width"] += first > seed.bit_length()
        s["direct_after_start"] += 0 < first == entry
        s["base_before_entry"] += first < entry
        s["extension_later_than_base"] += first < cuts[-1].time
        s["only_base"] += len(cuts) == 1
        s["wait_after_last_block"] += cuts[-1].time < entry
        s["multiple_at_once"] += any(a.time == b.time for a, b in zip(cuts, cuts[1:]))
        for key, value in (("first", first), ("after_first", entry-first),
                           ("after_last", entry-cuts[-1].time), ("entry", entry)):
            self.record(key, value, seed)
            self.times[key].append(value)
        self.record("blocks", len(cuts), seed)
        for d in OFFSETS:
            if entry >= d:
                depth = len(parse(values[entry - d]))
                c = self.offsets[d]
                c["eligible"] += 1
                c["base"] += depth > 0
                c["extended"] += depth > 1
                c["all_blocks"] += depth == len(cuts)
        for d in LAGS:
            c = self.lags[d]
            failed = False
            # Use every overlapping pair, even if both cuts have the same
            # timestamp. Ending the orbit never contributes a dummy cut.
            for j, (a, b) in enumerate(zip(cuts, cuts[d:])):
                wait = b.time - a.time
                key = a.phase, a.u
                outcome = wait, b.phase, b.u
                assert self.states[d].setdefault(key, outcome) == outcome
                delta = b.u.bit_length() - a.u.bit_length()
                c["pairs"] += 1
                c["before_entry"] += b.time < entry
                c["further_extension"] += j + d + 1 < len(cuts)
                c["simultaneous"] += wait == 0
                c["bits_" + compare(0, delta)] += 1
                c["value_" + compare(a.u, b.u)] += 1
                failed |= delta >= 0
                self.record(f"wait_{d}", wait, seed)
                self.record(f"bit_gain_{d}", delta, seed)
            c["seeds_with_pair"] += len(cuts) > d
            c["seeds_with_non_decrease"] += failed

    def report(self):
        for d, states in self.states.items():
            self.lags[d]["distinct_starts"] = len(states)
            self.lags[d]["distinct_non_decreasing"] = sum(
                v.bit_length() >= u.bit_length() for (_, u), (_, _, v) in states.items())
        medians = {key: median(times) for key, times in self.times.items() if times}
        return dict(seeds=self.seeds, medians=medians, maxima=self.maxima,
                    snapshots=self.offsets, extensions=self.lags)


def writers(stack, directory):
    directory.mkdir(parents=True, exist_ok=True)

    def make(name, header):
        f = stack.enter_context((directory / (name + ".csv")).open("w", newline=""))
        writer = csv.writer(f)
        writer.writerow(header.split())
        return writer.writerow

    return (make("seeds", "seed period entry first_base last_block depth"),
            make("cuts", "seed depth tick block phase remainder"),
            make("snapshots", "seed before_entry tick integer depth low_first_digits"))


def export(out, values, entry, cuts):
    seed = values[0]
    first, last = (cuts[0].time, cuts[-1].time) if cuts else ("", "")
    out[0]((seed, len(values) - entry, entry, first, last, len(cuts)))
    for depth, cut in enumerate(cuts, 1):
        out[1]((seed, depth, *cut))
    for d in OFFSETS:
        if cuts and entry >= d:
            y = values[entry - d]
            out[2]((seed, d, entry - d, y, len(parse(y)), blocks(y)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--csv", type=Path, help="write raw events to this directory")
    args = parser.parse_args()
    if not __debug__:
        parser.error("run without -O to keep verification enabled")
    check_rows()
    total = Stats()
    report = {}
    with ExitStack() as stack:
        out = writers(stack, args.csv) if args.csv else None
        for n in range(12, 17):
            group = Stats()
            for seed in range(1 << (n - 1), 1 << n):
                data = inspect(seed)
                group.add(*data)
                total.add(*data)
                if out:
                    export(out, *data)
            report[n] = group.report()
    report["all"] = total.report()
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
