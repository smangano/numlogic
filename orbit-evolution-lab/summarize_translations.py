"""Reduce the completed preliminary screen to counts and replayable examples.

The product comparison and example choices are retrospective. This script
reads recorded results only. It does not simulate the machines.
"""
import argparse
from collections import Counter
import json
from pathlib import Path

from screen_translations import CONTROL, CONTROLS, FAST, fingerprint


def selected(code, start, stride, ticks, delta):
    if code == CONTROL:
        return (start, stride, ticks, delta) in CONTROLS
    if code in (13815, 40374):
        if start in ((9, 10), (9, 10, 9, 10)):
            return stride == (4,) * len(start) and ticks in (4, 8)
        return (code == 13815 and start == (1, 9, 4, 1, 10)
                and stride == (0, 4, 4, 0, 4) and ticks == 4)
    return False


def reduce_file(directory, result, examples):
    code = result['code']
    path = directory / f'{code}.jsonl'
    if fingerprint(path) != result['sha256']:
        raise ValueError(f'{path} does not match the screen summary')
    by_free, pairs, comparisons, moving = Counter(), {}, 0, 0
    with path.open() as stream:
        for line in stream:
            record = json.loads(line)
            if record['code'] != code:
                raise ValueError(f'wrong scanner in {path}')
            start, stride, delta = (tuple(record[k]) for k in ('start', 'stride', 'delta'))
            t = record['ticks']
            n = sum(bool(s) for s in stride)
            by_free[n] += 1
            comparisons += 2**n + 3**n - 1
            if n >= 3 and any(s and d for s, d in zip(stride[1:-1], delta[1:-1])):
                moving += 1
            if selected(code, start, stride, t, delta):
                examples.append(line)
            if (t in (4, 8) and len(start) in (2, 4) and stride == (4,) * len(start)
                    and delta == (-t, t) * (len(start) // 2)):
                pairs.setdefault((t, len(start)), set()).add(start)
    c = Counter(result['counts'])
    if (any(by_free[n] != c[f'free_{n}'] for n in range(2, 6))
            or sum(by_free.values()) != c['fresh_passed']
            or c['fresh_passed'] != c['fresh_outside'] + c['fresh_extended']):
        raise ValueError(f'inconsistent counts for {code}')
    products = []
    for t in (4, 8):
        one = pairs.get((t, 2), set())
        two = pairs.get((t, 4), set())
        if one or two:
            products.append(dict(ticks=t, twoRuns=len(one), fourRuns=len(two),
                                 exactProduct=two == {a+b for a in one for b in one}))
    return dict(code=code, domains=c['domains'], fit=c['fit_passed'],
                passed=c['fresh_passed'], outside=c['fresh_outside'],
                additional=c['fresh_extended'], free2=by_free[2], free3=by_free[3],
                free4=by_free[4], free5=by_free[5], movingFreeInterior3Plus=moving,
                grouped=len(result['patterns']), comparisons=comparisons,
                stride4Products=products, sha256=result['sha256'])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    parser.add_argument('--out', required=True, type=Path)
    args = parser.parse_args()
    raw = json.loads((args.directory / 'summary.json').read_text())
    if (raw['format'] != 'oel.translation-screen.v1' or raw['status'] != 'sample-only'
            or tuple(r['code'] for r in raw['results']) != (CONTROL,) + FAST):
        raise ValueError('expected the completed preliminary translation screen')
    examples = []
    results = [reduce_file(args.directory, r, examples) for r in raw['results']]
    short = dict(format='oel.translation-counts.v1', status=raw['status'],
                 indices=raw['indices'], results=results)
    args.out.mkdir(parents=True, exist_ok=False)
    (args.out / 'summary.json').write_text(json.dumps(short, indent=2) + '\n')
    (args.out / 'examples.jsonl').write_text(''.join(examples))


if __name__ == '__main__':
    main()
