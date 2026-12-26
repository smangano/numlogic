"""Estimate two-lap image sizes by sampling a destination backwards.

Python 3.12+ for Random.binomialvariate. Only this supplementary check
uses simulation. Each trial draws a fresh wiring, then reuses it on lap 2.
Results are stratified by height. See notes/1494-laps.md.
"""
import csv
from math import sqrt
from pathlib import Path
from random import Random
import sys

from SmallMachine1494LapModels import read_levels


def uniform(trial, phases):
    """Number of laps (at most two) with a preimage of a random endpoint."""
    n0 = phases[0].n
    used = []
    k = 1
    n = n0
    for p in reversed(phases):
        hits = trial.binomialvariate(p.r, k/n)
        if not hits:
            return 0
        used.append((p.r-hits, n-k))
        k, n = hits, p.n
    # Each of the k phase-zero preimages can be the original endpoint.
    # If so, the endpoint is fixed. Otherwise the two reverse trees
    # are disjoint phase by phase. Unrevealed edges avoid the first tree.
    if trial.randrange(n0) < k:
        return 2
    for sources, targets in used:
        assert 0 < k <= targets
        k = trial.binomialvariate(sources, k/targets)
        if not k:
            return 1
    return 2


def draw(trial, k, n, one, two):
    """Sample k active sources without replacement. Return their incoming
    slot count and the remaining population by incoming degree."""
    assert k <= n
    slots = 0
    for _ in range(k):
        u = trial.randrange(n)
        if u < two:
            two -= 1
            slots += 2
        elif u < one+two:
            one -= 1
            slots += 1
        n -= 1
    return slots, (n, one, two)


def degree(trial, phases):
    # Draw root by degree and activity. The tuples for interior layers
    # include active vertices only. A slot is an incoming edge.
    root = phases[0]
    pick = trial.randrange(root.n)
    if pick < root.two:
        k = 2
        active = pick < root.b
    elif pick < phases[-1].r-root.two:
        k = 1
        active = pick-root.two < root.a-2*root.b
    else:
        return 0
    initial = k
    used = []
    for p in phases[:0:-1]:
        k, left = draw(trial, k, p.r, p.a-2*p.b, p.b)
        if not k:
            return 0
        used.append(left)
    # The k sources now come from phase zero. If the root isn't among
    # them, exclude it from this sample when it is an active source.
    if active and trial.randrange(root.r) < k:
        return 2
    k, _ = draw(trial, k, root.r-active,
                root.a-2*root.b-(active and initial == 1),
                root.b-(active and initial == 2))
    for remaining in used:
        if not k:
            return 1
        k, _ = draw(trial, k, *remaining)
    return 2 if k else 1


def sample(phases, h, draws, fixed):
    trial = Random(1494000 + 2*h + fixed)
    counts = [0, 0, 0]
    run = degree if fixed else uniform
    for _ in range(draws):
        counts[run(trial, phases)] += 1
    return counts[1]+counts[2], counts[2]


def summarize(rows, name, j):
    """Estimated total image and sampling standard error across heights."""
    total = variance = 0.
    for row in rows:
        n, draws = row['n'], row['draws']
        rate = row[f'{name}_hits{j}']/draws
        total += n*rate
        variance += n*n*rate*(1-rate)/(draws-1)
    return total, sqrt(variance)


def generate(level):
    h, n = level.height, level.phases[0].n
    draws = max(4096, (n+1023)//1024)
    row = dict(height=h, n=n, draws=draws)
    for fixed, name in enumerate(('uniform', 'degree')):
        row[name+'_hits1'], row[name+'_hits2'] = sample(level.phases, h, draws, fixed)
    return row


def report(results):
    """Sum counts over the requested heights. Do not average percentages."""
    with (results/'1494-laps.csv').open() as f:
        rows = [{k: float(v) for k, v in row.items()} for row in csv.DictReader(f)]
    with (results/'1494-laps-sample.csv').open() as f:
        samples = [{k: int(v) for k, v in row.items()} for row in csv.DictReader(f)]
    assert [r['height'] for r in rows] == list(range(1, 171))
    assert [r['height'] for r in samples] == list(range(48, 171))
    for r in samples:
        assert r['n'] == rows[r['height']-1]['n']
        for model in ('uniform', 'degree'):
            assert 0 <= r[model+'_hits2'] <= r[model+'_hits1'] <= r['draws']
    for low, high in [(20, 62), (48, 170), (63, 170)]:
        group = rows[low-1:high]
        print(f"Heights {low}–{high}, live starts {sum(r['n'] for r in group):,.0f}")
        for model in ('observed', 'uniform', 'degree'):
            prefix = '' if model == 'observed' else model+'_'
            print(model, end=' ')
            for key in ('s1', 'u1', 'merged', 's2', 'c1', 'c2'):
                print(f"{key}={sum(r[prefix+key] for r in group):,.6f}", end=' ')
            if model == 'observed':
                print(f"u2={sum(r['u2'] for r in group):,.0f}")
            elif low >= 48:
                estimates = [summarize(samples[low-48:high-47], model, k) for k in (1, 2)]
                print(' '.join(f"sample_u{i}={s:,.0f} (SE {se:,.0f})"
                               for i, (s, se) in enumerate(estimates, 1)))
            else:
                print()


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run without -O to enable verification")
    results = Path(__file__).resolve().parents[1] / 'results'
    if sys.argv[1:] == ['--summary']:
        report(results)
        sys.exit(0)
    rows = []
    for level in read_levels(results/'1494-laps.log.txt', results/'1494-boundary-b.log.txt'):
        if level.height < 48:
            continue
        row = generate(level)
        if not rows:
            writer = csv.DictWriter(sys.stdout, fieldnames=row, lineterminator='\n')
            writer.writeheader()
        rows.append(row)
        writer.writerow(row)
        sys.stdout.flush()
    for name in ('uniform', 'degree'):
        for j in (1, 2):
            print(name, j, *summarize(rows, name, j), file=sys.stderr)
