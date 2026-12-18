"""Recover the nonlinear two-bit sample from the seeded ring experiment."""
import argparse
import os
import sys
from collections import Counter
from itertools import product
from multiprocessing import Pool
from pathlib import Path
from random import Random

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from claude.review.checks.one_and_rings import all_die, make_F, rand_poly


def descriptions():
    """Reproduce the order and random draws in part 6, including repeats."""
    rng = Random(6)

    def taps(prob):
        return [rand_poly(rng) if rng.random() < prob else {} for _ in range(2)]

    for trial in range(1, 1501):
        matrix = [taps(.5), taps(.5)]
        v = [rng.getrandbits(1) for _ in range(2)]
        a, b = taps(.6), taps(.6)
        yield trial, (matrix, v, a, b)


def classify(item):
    trial, (matrix, v, a, b) = item
    nonlinear = any(v) and any(a) and any(b) and a != b
    tick = make_F(matrix, v, a, b, 2, 3)
    table = []
    # Pack two rows of three bits. The central outputs are at offsets 4 and 1.
    # Reading sites 0,1,2 gives the left, center, right inputs in that order.
    for word in product(range(4), repeat=3):
        packed = sum(((x >> k) & 1) << (i + 3*k)
                     for i, x in enumerate(word) for k in range(2))
        out = tick(packed)
        table.append(2*((out >> 4) & 1) + ((out >> 1) & 1))
    first = next((n for n in range(1, 8)
                  if not all_die(make_F(matrix, v, a, b, 2, n), 2*n)), 0)
    return trial, nonlinear, ''.join(map(str, table)), first, os.getpid()


def bound(table):
    """Check the two-symbol test or identify the exceptional local formula."""
    outputs = set(map(int, table))
    if len(outputs) == 2 and 0 in outputs:
        if all(table[16*l + 4*c + r] == '0'
               for l, c, r in product(outputs, repeat=3)):
            return 2
    for l, c, r in product(range(4), repeat=3):
        parity = (l ^ c ^ r) >> 1
        assert int(table[16*l + 4*c + r]) == (r & 1) * (2 - parity)
    return 5


def witness(table):
    row = (3, 1, 1, 3)
    trace = []
    for t in range(6):
        trace.append(''.join(map(str, row)))
        if t < 5:
            row = tuple(int(table[16*row[i-1] + 4*row[i] + row[(i+1) % 4]])
                        for i in range(4))
    return trace


def sample(pool):
    counts = Counter()
    workers = set()
    seen = {}
    survivors = {}
    for trial, nonlinear, table, first, pid in pool.imap(classify, descriptions(), chunksize=1):
        workers.add(pid)
        counts[nonlinear, first] += 1
        outcome = seen.setdefault(table, (nonlinear, first))
        assert outcome == (nonlinear, first)
        if nonlinear and not first:
            survivors.setdefault(table, []).append(trial)
    print('Sample workers used:', len(workers))
    print('Counts in order: no failure through 7, then first failure at 1 to 7')
    for flag in (False, True):
        print('Nonlinear' if flag else 'Linear', [counts[flag, n] for n in range(8)])
    assert len(seen) == 1047 and len(survivors) == 49 and counts[True, 0] == 53
    return survivors


def verify(survivors):
    lines = []
    bounds = Counter()
    for table, ids in survivors.items():
        lines.append(','.join(map(str, ids)) + ' ' + table)
        ticks = bound(table)
        bounds[ticks] += 1
        if ticks == 5:
            assert ids == [213]
            trace = witness(table)
            assert trace[-2:] == ['0002', '0000']
            print('Trial 213:', ' -> '.join(trace))
    assert bounds == {2: 48, 5: 1}
    expected = Path(__file__).with_suffix('.txt').read_text().splitlines()
    assert lines == expected, 'Recovered rules differ from the Lean input'
    print('All 49 tables match. Counts by extinction time:', dict(bounds))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs', type=int, default=os.cpu_count())
    args = parser.parse_args()
    if not __debug__:
        parser.error('Run without -O so all certificate checks are enabled')
    with Pool(args.jobs) as pool:
        verify(sample(pool))
