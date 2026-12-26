"""Find and replay delayed width records on table 1494. Standard library only.

Run from the repository root with python3 -B experiments/SmallMachine1494LateRecord.py.
This diagnostic is separate from the frozen cycle-guided training and test sets.
"""
from pathlib import Path
from random import Random

from SmallMachine1494Pairs import scan

LOG = (Path(__file__).resolve().parents[1] /
       'claude/review/checks/structure-1494/qrows-two-periods.txt')
SAMPLE = 235619509546840
ARCHIVED = 2103004728495380458


def trace(x, limit):
    """Include tick zero and stop at the first repeat or the inclusive limit."""
    visited, records = {}, []
    high = -1
    for t in range(limit + 1):
        if x in visited:
            return records, (visited[x], t, x)
        visited[x] = t
        w = x.bit_length()
        if w > high:
            records.append((t, w))
            high = w
        x = scan(0, x) >> 1
    return records, None


def sample():
    rng = Random(212)
    hits = []
    for i in range(4096):
        x = (1 << 47) + rng.getrandbits(47)
        records, _ = trace(x, 512)
        if records[-1][0] > 212:
            hits.append((i, x, *records[-1]))
    assert hits == [(230, SAMPLE, 255, 51), (1923, 272924152387587, 217, 55)]
    print('48-bit sample (zero-based draw, input, latest record tick, width):', hits)


def archive():
    seen = set()
    hits, late, unfinished = [], 0, 0
    for line, text in enumerate(LOG.read_text().splitlines(), 1):
        width, _, row = text.split()
        x = int(row, 16)
        assert x.bit_length() == int(width) and x not in seen
        seen.add(x)
        records, repeat = trace(x, 1024)
        unfinished += repeat is None
        late += sum(t > 212 for t, _ in records)
        if records[-1][0] > 212:
            hits.append((records[-1][0], line, x))
    hits.sort(reverse=True)
    assert (len(seen), len(hits), late, unfinished) == (11034, 28, 60, 6)
    assert hits[0] == (384, 556, ARCHIVED) and hits[1][0] < 384
    print(f'Archive: {len(hits)} of {len(seen)} inputs set {late} records after 212.'
          f' {unfinished} traces reached the cap without a repeat.')


def verify():
    a = trace(SAMPLE, 512)
    b = trace(ARCHIVED, 1024)
    assert a == ([(0, 48), (1, 49), (2, 50), (255, 51)], (462, 465, 58))
    times = [0, 10, 14, 18, 28, 32, 36, 46, 50, 54, 208, 212, 384]
    assert b == (list(zip(times, range(61, 74))), (641, 644, 58))
    for x, (records, repeat) in [(SAMPLE, a), (ARCHIVED, b)]:
        t, peak = records[-1]
        path = [x]
        for _ in range(repeat[1]):
            path.append(scan(0, path[-1]) >> 1)
        assert path[-4:] == [58, 11, 28, 58]
        # Start at the suffix that puts the new record just outside the window.
        i = t - 213
        prices = [max(y.bit_length() for y in path[j:j+213]) for j in (i, i+1)]
        assert prices == [peak-1, peak]
        print(x, 'records:', records, 'repeat:', repeat)
        print('  F:', path[i], '->', path[i+1], 'P212:', *prices)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O to keep all checks enabled.')
    sample()
    archive()
    verify()
