"""Replay the joint longest-run screen. See notes/small-machine-run-screen.md.

From the repo root run python3 -B experiments/SmallMachineRunScreen.py.
Use --print-only to print the two tables without comparing the note.
"""
import argparse
from functools import cache
from itertools import groupby
from pathlib import Path

from SmallMachineArithmetic import CODES, dec, prefix, require, step

BOUND = 1 << 13
SOLVED = {321, 17169, 25902, 28350}
GROWERS = {1611, 11286, 20358, 23643, 28724}
FAST = [c for c in CODES if c not in SOLVED | GROWERS]
NOTE = Path(__file__).resolve().parents[1] / "notes" / "small-machine-run-screen.md"

# (bits per digit, low bits omitted, digit). None takes the maximum
# over all individual digits. Order agrees with the two tables in the note.
TESTS = [(1, 0, 0), (1, 0, 1), (2, 0, None), (2, 1, None)] + [
    (2, offset, d) for offset in (0, 1) for d in range(4)
]


def runs(x, width, offset):
    """Yield the digit, start index and length of each run, low end first."""
    x >>= offset
    count = (x.bit_length() + width - 1) // width
    digits = ((x >> (i * width)) & ((1 << width) - 1) for i in range(count))
    start = 0
    for digit, group in groupby(digits):
        length = len(list(group))
        yield digit, start, length
        start += length


@cache
def scores(x):
    best = []
    for width, offset in ((1, 0), (2, 0), (2, 1)):
        lengths = [0] * (1 << width)
        for d, _, length in runs(x, width, offset):
            lengths[d] = max(lengths[d], length)
        best.append(lengths)
    binary, pairs, shifted = best
    return (*binary, max(pairs), max(shifted), *pairs, *shifted)


def repeat_stats(tick):
    """First repeated state, least seed attaining the maximum, largest period."""
    latest = least = period = 0
    for seed in range(BOUND):
        seen = {}
        x = seed
        for t in range(131):
            if x in seen:
                if t > latest:
                    latest, least = t, seed
                period = max(period, t - seen[x])
                break
            seen[x] = t
            x = tick(x)
        else:
            raise RuntimeError(f"No repeat by the reported tick 130 for seed {seed}")
    return latest, least, period


def duplicate(x, start, end, extra):
    """Insert extra copies of bits [start, end) immediately after the block."""
    high = x >> end
    width = end - start
    block = (x >> start) & ((1 << width) - 1)
    for _ in range(extra):
        high = (high << width) | block
    return (high << end) | (x & ((1 << end) - 1))


def check_loop(table, test, seed):
    """Exhibit a repeatable scanner path inside the counted output run."""
    width, offset, target = TESTS[test]
    y = step(table, 3, seed)
    before, after = scores(seed)[test], scores(y)[test]
    require(after >= max(4, before), "Need a nonshrinking output run of length >= 4")
    i = next(i for d, i, n in runs(y, width, offset)
             if n == after and (target is None or d == target))
    # Input block [a,b) corresponds to bits [a-1,b-1) after the drop.
    # The four cuts lie inside the same periodic output segment.
    cuts = {}
    for j in range(1, 5):
        b = offset + (i + j) * width
        state, _ = prefix(table, b, seed)
        if state in cuts:
            a = cuts[state]
            break
        cuts[state] = b
    else:
        raise RuntimeError("Four distinct states on a three-state machine")
    # Spot checks of the bit alignment. The unbounded argument uses the
    # state equality and digit boundaries above, not a limit on copies.
    for extra in (1, 5, 41):
        x1 = duplicate(seed, a, b, extra)
        y1 = duplicate(y, a - 1, b - 1, extra)
        delta = extra * ((b - a) // width)
        require(step(table, 3, x1) == y1, "Duplicated emissions misaligned")
        require(scores(x1)[test] <= before + delta and scores(y1)[test] >= after + delta,
                "Run comparison failed")


def check_cap(table, digit):
    """No block of three copies of this base-four digit can be emitted."""
    states = set(range(3))
    for bit in (digit & 1, digit >> 1) * 3:
        states = {nxt for (q, _), (nxt, out) in table.items() if q in states and out == bit}
    require(not states, "A forbidden block can be emitted")


def screen(code):
    table = dec(code, 3)

    @cache
    def tick(x):
        return step(table, 3, x)

    floors = [0] * len(TESTS)
    witnesses = [None] * len(TESTS)
    for x in range(BOUND):
        for t, (a, b) in enumerate(zip(scores(x), scores(tick(x)))):
            if b >= a:
                floors[t] = max(floors[t], b)
                if b >= 4 and witnesses[t] is None:
                    witnesses[t] = x
    for t, seed in enumerate(witnesses):
        if seed is not None:
            check_loop(table, t, seed)
        else:
            width, _, digit = TESTS[t]
            require(code == 315 and width == 2 and digit in (1, 2) and floors[t] == 2,
                    f"Unresolved test {code}, {TESTS[t]}")
            check_cap(table, digit)
    return (*repeat_stats(tick), *floors[:4]), witnesses


def check_examples():
    left, right = dec(315, 3), dec(321, 3)
    changes = {key: (left[key], right[key]) for key in left if left[key] != right[key]}
    require(changes == {(0, 1): ((2, 0), (2, 1))}, "Unexpected change to 315/321")
    for n in range(1, 8):
        x = (4**n - 1) // 3
        require(step(left, 3, x) == 2**(2*n - 1) and step(right, 3, x) == 2*x,
                "Alternating example")
    for seed, offset, digit in ((100, 0, 1), (17, 0, 2), (49, 1, 1), (140, 1, 2)):
        t = TESTS.index((2, offset, digit))
        require(scores(seed)[t] <= scores(step(left, 3, seed))[t] == 2, "Sharp cap")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--print-only", action="store_true")
    args = parser.parse_args()
    require(len(FAST) == len(set(FAST)) == 15, "Roster changed")
    check_examples()
    for code, expected in ((321, 1), (25902, 0), (28350, 0)):
        table = dec(code, 3)
        pairs = ((scores(x)[0], scores(step(table, 3, x))[0]) for x in range(BOUND))
        require(max(b for a, b in pairs if b >= a) == expected, f"Control {code}")

    rows, loops = [], []
    for code in FAST:
        measurements, witnesses = screen(code)
        rows.append((code, *measurements))
        loops.append((code, *("cap" if x is None else x for x in witnesses)))
    require(sum(row.count("cap") for row in loops) == 4, "Unexpected count of caps")
    lines = [] if args.print_only else NOTE.read_text(encoding="utf-8").splitlines()
    for group in (rows, loops):
        for row in group:
            line = "| " + " | ".join(map(str, row)) + " |"
            print(line)
            require(args.print_only or line in lines, "Printed table differs from note")
        print()
    print("15 tables, 60 primary exclusions, 116 individual digit exclusions, 4 tight caps.")


if __name__ == "__main__":
    main()
