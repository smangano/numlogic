"""Check the period table from all repeat leaves of the integer 24/65 tree.

Independently of Claude's word-based counting algorithm, iterate subsets
of each leaf directly. Count each reduced orbit once at its least tuple.
See notes/lattice-2465.md for why this covers arbitrary dimensions.
"""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
import csv
from itertools import combinations
from math import gcd
from pathlib import Path

from LatticeAllDimensions import explore, maxima


def subsets(xs):
    for size in range(1, len(xs) + 1):
        yield from combinations(xs, size)


def step(state):
    if any(x % 2 for x in state):
        return "A", tuple((3*x + x % 2) // 2 for x in state)
    return "E", tuple(x // 2 for x in state)


def from_root(m):
    leaves = []

    def record(state, steps, active):
        leaves.append((state, steps, active))

    *counts, hits = explore(m, 65, 41, on_repeat=record)
    if hits or len(leaves) != counts[-1]:
        raise RuntimeError(f"Unexpected repeat data at maximum {m}")
    return counts, leaves


def check_leaves(jobs):
    words = defaultdict(set)
    reduced = defaultdict(set)
    histogram = Counter()
    with Path(__file__).with_name("LatticeAllDimensions.csv").open() as src:
        reference = [list(map(int, r)) for r in list(csv.reader(src))[1:]]
    roots = maxima(65, 41)
    if [r[0] for r in reference] != list(roots):
        raise RuntimeError("Incomplete reference table")
    with ProcessPoolExecutor(max_workers=jobs) as pool:
        for ref, (counts, leaves) in zip(reference, pool.map(from_root, roots), strict=True):
            if counts != ref:
                raise RuntimeError(f"Tree mismatch: {counts} vs {ref}")
            for start, length, a in leaves:
                if gcd(length, a) != 1 or 65*a > 41*length:
                    raise RuntimeError(f"Check leaf {start}, {length}, {a}")
                histogram[length, a] += 1
                trajectory, word = [], ""
                state = start
                for _ in range(length):
                    trajectory.append(state)
                    branch, state = step(state)
                    word += branch
                if state != start or word.count("A") != a:
                    raise RuntimeError(f"Failed to replay {start}")
                rotation, values = min((word[i:]+word[:i], v) for i, v in enumerate(trajectory))
                words[rotation].update(values)

                # Direct shared-branch dynamics on each subset. Keep a cycle
                # only when it realizes the same branches around the whole lap.
                for subset in subsets(start):
                    orbit = []
                    state = subset
                    for expected in word:
                        orbit.append(state)
                        actual, state = step(state)
                        if actual != expected:
                            break
                    else:
                        if state != subset or len(set(orbit)) != length:
                            raise RuntimeError(f"Invalid period at {subset}")
                        reduced[length].add(min(orbit))
    print("Repeat leaves (period, active ticks):", sorted(histogram.items()))
    for word in sorted(words, key=lambda w: (len(w), w)):
        print(word, sorted(words[word]))
    by_size = {q: dict(sorted(Counter(map(len, orbits)).items()))
               for q, orbits in reduced.items()}
    for length, counts in sorted(by_size.items()):
        print(f"Period {length}, reduced counts by support size:", counts)
    if histogram != {(2, 1): 487, (5, 3): 149, (8, 5): 423, (46, 29): 77}:
        raise RuntimeError("Repeat table disagrees with the recorded counts")
    if by_size != {2: {1: 1}, 5: {2: 1}, 8: {2: 5, 3: 11, 4: 6, 5: 1}, 46: {2: 1}}:
        raise RuntimeError("Unexpected reduced orbit counts")


def check_negative():
    # If a negative coordinate returns at length L, then 3^a > 2^L.
    # On magnitudes, each active factor (before halving) is >= 3-1/m,
    # where m is the minimum over the lap of the maximum magnitude.
    for length in (2, 5, 8, 46):
        least_a = next(a for a in range(length+1) if 3**a > 2**length)
        if 29**least_a <= 2**length * 10**least_a:
            raise RuntimeError(f"Cannot bound m below 10 for length {length}")
    first = Counter()
    for start in subsets(range(-9, 0)):
        state = start
        for t in range(1, 47):
            _, state = step(state)
            if state == start:
                first[t] += 1
                break
        else:
            first[None] += 1
    print("First signed returns through 46 (None means no return):", dict(first))
    if first != {None: 499, 3: 11, 1: 1}:
        raise RuntimeError("Check negative supports")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--negative-only", action="store_true")
    args = parser.parse_args()
    check_negative()
    if not args.negative_only:
        check_leaves(args.jobs)
