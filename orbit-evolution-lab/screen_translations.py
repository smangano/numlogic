"""M15 preliminary screen. Passing both finite grids gives a candidate only.

From orbit-evolution-lab run python3 -B screen_translations.py --out runs/translation-01
The first scanner is a mandatory regression control. Keep the increasing horizons
separate even when the changes happen to be proportional.
"""
import argparse
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import re
from time import monotonic

from oel import scanner

CONTROL = 13820
FAST = (1494, 13814, 13815, 14031, 14247, 40338, 40374)
TICKS = 8
WIDTHS = (2, 3, 4, 5)
MODULI = (2, 3, 4)
FIT = (0, 1)
FRESH = (0, 7, 16)
RUNS = re.compile("1+|0+")


def word(lengths):
    """The most significant run consists of ones."""
    x = 0
    for i, k in enumerate(reversed(lengths)):
        x <<= k
        if i % 2 == 0:
            x += (1 << k) - 1
    return x


def changes(rows, start):
    """Same number of maximal runs implies the same alternating symbols."""
    x = word(start)
    found = {}
    for t in range(1, TICKS + 1):
        x = scanner.tick(rows, x)
        if not x:
            continue
        blocks = RUNS.findall(bin(x)[2:])
        if len(blocks) == len(start):
            found[t] = tuple(len(b) - n for b, n in zip(reversed(blocks), start))
    return found


def domains(width, m):
    minima = (*range(1, m+1), *range(9, 9+m))
    if m == 2:
        minima += (3, 4, 7, 8)
    choices = ((1, 0), (2, 0)) + tuple((a, m) for a in minima)
    for guard in product(choices, repeat=width):
        start, stride = zip(*guard)
        if stride.count(0) <= width-2:
            yield start, stride


@lru_cache(None)
def offsets(stride, indices):
    axes = [(0,) if d == 0 else tuple(d*i for i in indices) for d in stride]
    # Change one coordinate first. Both grids share only the fitted minimum.
    return sorted((p for p in product(*axes) if any(p)),
                  key=lambda p: sum(bool(x) for x in p))


def eliminate(lookup, start, stride, alive, indices):
    """Remove failures in place, returning the first counterexample per horizon."""
    for off in offsets(stride, indices):
        if not alive:
            return
        point = tuple(a+b for a, b in zip(start, off))
        actual = lookup(point)
        for t, shift in list(alive.items()):
            if actual.get(t) != shift:
                del alive[t]
                yield t, shift, point


def category(stride, delta):
    outer = stride[0] and stride[-1] and not any(stride[1:-1])
    if len(stride) <= 4 and outer and not any(delta[1:-1]):
        return 'outside'
    return 'extended'


def fingerprint(path):
    h = sha256()
    with path.open('rb') as source:
        for chunk in iter(lambda: source.read(65536), b''):
            h.update(chunk)
    return h.hexdigest()


def record(code, start, stride, t, shift):
    return dict(code=code, start=start, stride=stride, ticks=t, delta=shift)


# References appear only in the evaluator. The common generator receives rows.
CONTROLS = {
    ((7,1,1), (2,0,2), 6, (-6,0,6)): 'six',
    ((3,1,1,1,1), (2,0,2,0,2), 1, (-1,0,0,0,1)): 'D_odd',
    ((2,1,1,1,1), (2,0,2,0,0), 1, (-1,0,2,0,0)): 'D_even_odd_c1',
}


def candidates(rows, counts, misses):
    @lru_cache(160000)
    def lookup(lengths):
        return changes(rows, lengths)

    try:
        for width in WIDTHS:
            for m in MODULI:
                for start, stride in domains(width, m):
                    counts['domains'] += 1
                    first = lookup(start)
                    counts['shape_mismatch'] += TICKS - len(first)
                    alive = {t: d for t, d in first.items() if any(d)}
                    counts['zero_shift'] += len(first) - len(alive)
                    counts['proposed'] += len(alive)
                    if not alive:
                        continue
                    for phase, indices in (('fit', FIT), ('fresh', FRESH)):
                        for t, d, bad in eliminate(lookup, start, stride, alive, indices):
                            kind = category(stride, d)
                            counts[phase+'_rejected'] += 1
                            key = phase+'_'+kind
                            if key not in misses:
                                misses[key] = dict(start=start, stride=stride, ticks=t,
                                                  delta=d, counterexample=bad)
                        counts[phase+'_passed'] += len(alive)
                        for d in alive.values():
                            counts[phase+'_'+category(stride, d)] += 1
                        if not alive:
                            break
                    for t, d in alive.items():
                        yield start, stride, t, d
    finally:
        lookup.cache_clear()


def screen(code, directory):
    rows = scanner.table([list(divmod(code // 6**i % 6, 2)) for i in range(6)])
    counts, misses, controls = Counter(), {}, set()
    patterns = Counter()
    path = directory / f'{code}.jsonl'
    with path.open('x') as stream:
        for start, stride, t, delta in candidates(rows, counts, misses):
            key = start, stride, t, delta
            if code == CONTROL and key in CONTROLS:
                controls.add(CONTROLS[key])
            packet = record(code, *key)
            stream.write(json.dumps(packet, separators=(',', ':')) + '\n')
            free = tuple(i for i, step in enumerate(stride) if step)
            counts[f'free_{len(free)}'] += 1
            counts['interior_change'] += int(any(delta[1:-1]))
            counts['free_interior_change'] += int(any(
                u and v for u,v in zip(stride[1:-1],delta[1:-1])))
            layout = tuple(None if d else a for a,d in zip(start,stride))
            patterns[layout,t,delta] += 1
    if code == CONTROL and controls != set(CONTROLS.values()):
        raise RuntimeError(f'control failed, found only {sorted(controls)}')
    if (counts['domains']*TICKS != counts['shape_mismatch'] + counts['zero_shift'] + counts['proposed']
            or counts['proposed'] != counts['fit_rejected'] + counts['fit_passed']
            or counts['fit_passed'] != counts['fresh_rejected'] + counts['fresh_passed']
            or counts['fresh_passed'] != sum(patterns.values())):
        raise RuntimeError('horizon accounting mismatch')
    return dict(code=code, counts=dict(counts), controls=sorted(controls),
                examples_of_misses=misses, file=path.name, sha256=fingerprint(path),
                patterns=[dict(layout=s, ticks=t, delta=d, guards=n)
                          for (s,t,d),n in patterns.items()])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', required=True, type=Path)
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=False)
    results = []
    for code in (CONTROL,) + FAST:
        before = monotonic()
        result = screen(code, args.out)
        results.append(result)
        c = Counter(result['counts'])
        print(code, 'fit', c['fit_passed'], 'fresh', c['fresh_passed'],
              'interior change', c['interior_change'], 'patterns', len(result['patterns']),
              f'{monotonic()-before:.2f}s', flush=True)
    summary = dict(format='oel.translation-screen.v1', status='sample-only',
                   indices=dict(fit=FIT, fresh=FRESH), results=results)
    (args.out / 'summary.json').write_text(json.dumps(summary, indent=2) + '\n')


if __name__ == '__main__':
    main()
