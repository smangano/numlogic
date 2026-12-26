"""Check the 1494 period-48 boundary experiment. See notes/1494-period-96.md.

The positional argument is the index-only auditor. Supply --fertile to run
the wider original search as well. Both modes write the same CSV to stdout.
"""
import argparse
import csv
import re
import subprocess
import sys
from collections import defaultdict
from pathlib import Path

from SmallMachine1494PeriodicCuts import ROOT, inputs, interface, orbit

SOURCE = ROOT / "claude/review/checks/scanner-duality/periodic-cuts/period48-1494.txt"
CUTS = range(16, 41)
HEIGHT = 70
CAP = 12_000_000


def source():
    p, width, *bits = SOURCE.read_text().split()
    rows = tuple(int(b[::-1], 2) for b in bits)
    assert int(p) == len(rows) == 48 and min(rows) == rows[0]
    assert all(len(b) == int(width) for b in bits)
    assert rows == orbit(rows[0], 48)
    return rows


def run_fertile(exe, rows, lo, hi, height):
    w = max(x.bit_length() for x in rows)
    line = ' '.join([str(len(rows)), str(w)] + [format(x, f'0{w}b')[::-1] for x in rows])
    run = subprocess.run([exe, str(height), str(CAP), str(hi+1), 'audit', str(lo)],
                         input=line+'\n', text=True, capture_output=True, check=True)
    stats = {}
    for row in csv.DictReader(run.stderr.splitlines()):
        key = int(row['cut']), int(row['height'])
        assert key not in stats and row['cycle'] == '1' and row['status'] != 'cap', row
        stats[key] = int(row['candidates']), int(row['live']), row['status']
    hits = defaultdict(list)
    for d, h, p, v in re.findall(r'\[(\d+),(\d+),(\d+),([0-9a-f]+)\]', run.stdout):
        hits[int(d), int(h)].append((int(p), int(v, 16)))
    return stats, hits


def replay(rows, d, h, graph_period, v):
    # A cycle in the graph carries a phase clock. Its integer period can be smaller.
    assert 0 <= v < 1 << h and graph_period % len(rows) == 0
    x = (rows[0] >> d << h) | v
    from SmallMachine1494Pairs import scan
    full = [x]
    for _ in range(graph_period):
        full.append(scan(0, full[-1]) >> 1)
    assert full[-1] == x
    period = full.index(x, 1)
    laps = graph_period // len(rows)
    assert graph_period % period == 0
    high, trace = interface(rows, d)
    assert interface(full[:-1], h) == (high*laps, trace*laps)
    return period, min(full)


def controls(exe, known, rows):
    # The search receives just the source. The third example needs >64 output bits.
    for parent, d, h, child in [(known['P05'], 20, 38, known['C01']),
                                (known['C16'], 16, 28, rows),
                                (known['P05'], 52, 70, known['C01'])]:
        stats, hits = run_fertile(exe, parent, d, d, h)
        assert stats[d, h][2] == 'limit'
        v = child[0] % (1 << h)
        assert (len(child), v) in hits[d, h]
        assert replay(parent, d, h, len(child), v) == (len(child), child[0])
        if h == 70:
            assert v == 0xcc6d35b2815216d5e and v.bit_length() > 64


def audit(exe, rows):
    lines = []
    for d in CUTS:
        _, trace = interface(rows, d)
        codes = ' '.join(str(2*q+b) for q, b in trace)
        lines.append(f'{d} 48 {HEIGHT} {codes}\n')
    out = subprocess.run([exe], input=''.join(lines), text=True, capture_output=True, check=True)
    result = {}
    for line in out.stdout.splitlines():
        d, h, live, *periods = map(int, line.split())
        assert (d, h) not in result
        result[d, h] = live, periods
    return result


def check(rows, known, independent, original=None):
    # At d=27 the upper words repeat after 24 ticks but one entering state differs.
    upper, trace = interface(rows, 27)
    assert upper[:24] == upper[24:]
    assert [(i, trace[i], trace[i+24]) for i in range(24) if trace[i] != trace[i+24]] == [
        (8, (0, 0), (2, 1))]
    assert upper[8] % 2 == 0
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow(['cut', 'boundary_period', 'last_height', 'stop', 'live_at_last',
                     'peak_live', 'candidate_vertices', 'graph_cycles', 'height/true_period/id'])
    total = cycles = checked = 0
    for d in CUTS:
        high, trace = interface(rows, d)
        bp = next(p for p in range(1, 49) if 48 % p == 0 and
                  (high[:p]*(48//p), trace[:p]*(48//p)) == (high, trace))
        assert bp == (48 if d < 28 else 24)
        # Expected witnesses, checked against independent counts and lengths.
        matches = {d: [('D', rows)]}
        if d >= 28:
            matches[d].append(('D', rows[24:]+rows[:24]))
            matches[d-12] = [('C16', known['C16'])]
            matches[d+11] = [('C24', known['C24'])]
        for h, witnesses in matches.items():
            for _, child in witnesses:
                assert replay(rows, d, h, 48, child[0] % (1 << h)) == (len(child), min(child))
        prev, peak, count, rings = 48, 0, 0, 0
        for h in range(1, HEIGHT+1):
            live, periods = independent.pop((d, h))
            expected = sorted((48, child[0] % (1 << h)) for _, child in matches.get(h, []))
            assert periods == [p for p, _ in expected], (d, h, periods)
            status = 'dead' if live == 0 else 'limit' if h == HEIGHT else 'live'
            if original is not None:
                stats, hits = original
                assert stats.pop((d, h)) == (2*prev, live, status)
                assert sorted(hits.pop((d, h), [])) == expected
            checked += 1
            rings += len(periods)
            count += 2*prev
            prev, peak = live, max(peak, live)
            if not live:
                break
        assert (h, status) == ((d+24, 'dead') if d < 28 else (HEIGHT, 'limit'))
        total += count
        cycles += rings
        labels = [f'{j}/{len(child)}/{name}' for j in sorted(matches) for name, child in matches[j]]
        writer.writerow([d, bp, h, status, live, peak, count, rings, ' '.join(labels)])
    assert not independent and (original is None or not any(original))
    print(f'{checked} levels, {total} candidate vertices, {cycles} graph cycles', file=sys.stderr)


def main():
    if not __debug__:
        raise RuntimeError('Run without -O to enable verification')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('audit', type=Path)
    parser.add_argument('--fertile', type=Path)
    args = parser.parse_args()
    rows, known = source(), inputs()
    original = None
    if args.fertile:
        exe = args.fertile.resolve()
        controls(exe, known, rows)
        original = run_fertile(exe, rows, min(CUTS), max(CUTS), HEIGHT)
    check(rows, known, audit(args.audit.resolve(), rows), original)


if __name__ == '__main__':
    main()
