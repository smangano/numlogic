"""Find and replay a joint prefix collision on the archived 57-bit climb.

Run with python3 -B experiments/SmallMachine1494Ladder.py from the root.
The separate Lean proof checks the orbit and both observations from scratch.
"""
from functools import cache

from SmallMachine1494Pairs import TABLE, scan
from SmallMachine1494TopCheck import LOG, segment

SEED = 0x1e6da0363a6e6ec


@cache
def column(x):
    """Read the entering state at the original top cut on each tick.

    At time t there are n-t positions below the cut. Keep leading zero
    cells when counting them. The last entry, at t=n, is the fresh A.
    """
    letters = []
    for below in range(x.bit_length(), -1, -1):
        q = 0
        for i in range(below):
            q = TABLE[q][(x >> i) & 1][0]
        letters.append('ABC'[q])
        x = scan(0, x) >> 1
    return ''.join(letters)


def observation(x):
    return bin(x)[2:], column(x)


def shared(left, right):
    for i, (a, b) in enumerate(zip(left, right)):
        if a != b:
            return left[:i]
    return left[:len(right)]


def find(rows, k):
    """Seek a cycle that is witnessed on a single finite orbit.

    Take the last visit to each intermediate width before the proposed
    endpoint. No claim of being the last visit on the infinite orbit.
    """
    widths = [x.bit_length() for x in rows]
    for i, x in enumerate(rows[:-1]):
        if widths[i+1] != widths[i]+1:
            continue
        last = {widths[i]: i}
        for j in range(i+1, len(rows)-1):
            if widths[j] <= widths[i]:
                break
            last[widths[j]] = j
            if widths[j+1] != widths[j]+1:
                continue
            overlap = tuple(shared(*pair)
                            for pair in zip(observation(x), observation(rows[j])))
            if min(map(len, overlap)) < k:
                continue
            cuts = [last[w] for w in range(widths[i], widths[j]+1)]
            for u, v in zip(cuts, cuts[1:]):
                assert u < v
                assert widths[u]+1 == widths[u+1] == widths[v] == min(widths[u+1:v+1])
                assert widths[v+1] == widths[v]+1
            return cuts, overlap
    raise ValueError('No single-orbit collision found in this sample')


def verify():
    archived = next(line.split() for line in LOG.read_text().splitlines()
                    if f'witness {SEED:#x} ' in line)
    rows = segment(SEED, int(archived[4]))
    cuts, (high, states) = find(rows, 16)
    assert cuts == [33, 43, 47, 51]
    assert (len(high), len(states)) == (20, 39)
    print(f'Seed {SEED:#x}, tick / width / input / moves to next cut')
    for i, j in zip(cuts, cuts[1:]+[cuts[-1]]):
        moves = ''.join({1: 'G', -2: 'S'}[rows[t+1].bit_length()-rows[t].bit_length()]
                        for t in range(i, j))
        print(i, rows[i].bit_length(), rows[i], moves or '(next move G)')
    print(f'First {len(high)} bits: {high}')
    print(f'First {len(states)} states: {states}')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions for this check.')
    verify()
