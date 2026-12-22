"""Repeat PR 39 on the historical fifteen and five and check return periods.

Run python3 -B experiments/SmallMachineComparison.py from the repo root.
Output comparison only at width 12 and extensions through 17. The separate
cycle witnesses include large seeds from claude/machines/cyc*.txt.
"""
from collections import defaultdict, deque
from functools import lru_cache
from math import lcm
from pathlib import Path

from SmallMachineArithmetic import dec, require, step, zero_tail
from SmallMachineRunScreen import FAST, GROWERS

OPEN_FAST = (14247, 13814, 40338, 13815, 40374, 1494, 14031)
CONTROLS = sorted(set(FAST) - set(OPEN_FAST))
WIDTH, END = 12, 17
SIZE = 1 << WIDTH
NOTE = Path(__file__).resolve().parents[1] / "notes" / "open-machine-comparison.md"

# (seed, least period). These partial lists suffice for divisibility tests.
CYCLES = {
    14247: [(0, 2), (15, 6)],
    13814: [(0, 2), (9, 6)],
    40338: [(0, 1), (1, 4)],
    13815: [(0, 2), (15, 13), (2046, 15)],
    40374: [(0, 1), (2, 9), (42, 10)],
    1494: [(0x1d3cbdf3575, 12), (0x1de7, 18), (0x1635b9e28df, 21)],
    14031: [(0x3a797be597, 12), (0x1db1b, 18), (0xef381, 21)],
}


def period_multiple(code):
    table = dec(code, 3)
    for seed, period in CYCLES[code]:
        x = seed
        for i in range(1, period + 1):
            x = step(table, 3, x)
            require((x == seed) == (i == period), (code, seed, period))
    return lcm(*(p for _, p in CYCLES[code]))


def sample_size(lo, hi):
    """One seed per current output, plus the unmatched genuinely new children.

    lo[x] is the output at width 12. hi is in numeric order at width 13.
    For each new child, try to give it its own parent by an alternating path.
    """
    parents = defaultdict(set)
    zero = set(hi[:SIZE])
    for y, z in zip(lo, hi[SIZE:]):
        if z not in zero:
            parents[z].add(y)
    owner = {}
    for start in parents:
        queue = deque([start])
        previous = {start: None}
        while queue:
            z = queue.popleft()
            for y in parents[z]:
                if y not in owner:
                    # Reverse the path, ending at the previously unmatched start.
                    while True:
                        owner[y] = z
                        if z == start:
                            break
                        z, y = previous[z]
                    queue.clear()
                    break
                other = owner[y]
                if other not in previous:
                    previous[other] = (z, y)
                    queue.append(other)

    # A lower bound certificate: all children reachable from an unmatched
    # child have between them fewer parents by exactly the unmatched count.
    missing = set(parents) - set(owner.values())
    reached = set(missing)
    queue = deque(missing)
    while queue:
        for y in parents[queue.popleft()]:
            if owner[y] not in reached:
                reached.add(owner[y])
                queue.append(owner[y])
    neighbours = {y for z in reached for y in parents[z]}
    require(len(reached) - len(neighbours) == len(missing), "bad lower bound")

    # Check the upper bound with actual seeds, not just a matching size.
    pairs = {(y, z): x for x, (y, z) in enumerate(zip(lo, hi[SIZE:]))}
    chosen = {pairs[y, z] for y, z in owner.items()}
    chosen.update(pairs[next(iter(parents[z])), z] for z in missing)
    representatives = {y: x for x, y in enumerate(lo)}
    chosen.update(representatives[y] for y in set(lo) - {lo[x] for x in chosen})
    require({lo[x] for x in chosen} == set(lo), "current output lost")
    require({hi[x+b] for x in chosen for b in (0, SIZE)} == set(hi), "next output lost")
    require(len(chosen) == len(set(lo)) + len(missing), "sample not minimal")
    return len(chosen)


def compare(code):
    table = dec(code, 3)
    tail = zero_tail(table)

    @lru_cache(None)
    def scan(q, x):
        if not x:
            return tail[q]
        dest, bit = table[q, x & 1]
        return bit + 2 * scan(dest, x >> 1)

    def tick(x):
        return scan(0, x) >> 1

    # Independent direct tick on every one of the original inputs.
    require(all(tick(x) == step(table, 3, x) for x in range(SIZE)), "bad tick")
    layers = {}
    for n in range(WIDTH, END + 1):
        values = list(range(1 << n))
        for _ in range(n):
            values = [tick(x) for x in values]
        layers[n] = values
    lo, hi = layers[WIDTH], layers[WIDTH + 1]
    require([tick(y) for y in lo] == hi[:SIZE], "bad zero extension")
    pairs = set(zip(lo, hi[SIZE:]))
    # For x < 4096, layer n contributes the outputs for all n-12 added bits.
    vectors = {tuple(y for layer in layers.values() for y in layer[x::SIZE])
               for x in range(SIZE)}
    result = (len(set(lo)), len(set(hi)), sample_size(lo, hi), len(pairs), len(vectors))
    if code == 14247:
        require(result == (31, 37, 32, 92, 140), "PR 39 baseline")
    if code in (11286, 23643, 28724):
        require(result == (SIZE, 2*SIZE, SIZE, SIZE, SIZE), "permutation baseline")
    scan.cache_clear()
    return result


def main():
    note = NOTE.read_text().splitlines()
    print("group code outputs12 outputs13 minSeeds pairs through17")
    for group, codes in (("fast", OPEN_FAST), ("growth", sorted(GROWERS)),
                         ("solved", CONTROLS)):
        for code in codes:
            row = (group, code, *compare(code))
            print(*row, flush=True)
            require("| " + " | ".join(map(str, row)) + " |" in note, row)
    for code in OPEN_FAST:
        periods = ", ".join(str(p) for _, p in CYCLES[code])
        multiple = period_multiple(code)
        print(code, periods, "require a multiple of", multiple)
        require(f"| {code} | {periods} | {multiple} |" in note, code)


if __name__ == "__main__":
    main()
