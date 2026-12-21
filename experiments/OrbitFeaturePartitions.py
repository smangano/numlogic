"""Partition sensitivity of the direct choice models on the frozen development data."""

from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
import json

import numpy as np

from OrbitFeatureObjective import SEEDS, load, fit_method, orders, score
from OrbitFeaturePilot import folds

PARTITION_SEEDS = range(20000, 20012)
METHODS = ('GO', 'difference', 'difference-family', 'pair', 'pair-family', 'logistic', 'logistic-family', 'time-pair')


def alternate_folds(groups, seed):
    keys = sorted(set(groups), key=lambda k: sha256(f'{seed}/{k}'.encode()).digest())
    for i in range(5):
        val = np.isin(groups, keys[i::5])
        yield ~val, val


def run_fold(args):
    key, tr, val, ids, groups, x, y, costs = args
    assert set(groups[tr]).isdisjoint(groups[val])
    tie = int(np.argmax((y[tr] * costs[tr, ::-1]).sum(axis=0)))
    predictions = {}
    for method in METHODS:
        seeds = SEEDS[:1] if method.startswith('logistic') else SEEDS
        out = [orders(fit_method(method, x[tr], y[tr], groups[tr], costs[tr], x[val], s), tie) for s in seeds]
        if len(out) == 1:
            out = out * len(SEEDS)
        predictions[method] = out
    return key, val, predictions


def main(workers):
    ids, groups, names, x, y, costs = load()
    partitions = {'original': list(folds(groups))}
    partitions.update({str(s): list(alternate_folds(groups, s)) for s in PARTITION_SEEDS})
    # Evaluate one held family at a time, including every neither-only family.
    partitions['LOFO'] = [(groups != g, groups == g) for g in sorted(set(groups))]
    tasks = [(key, tr, val, ids, groups, x, y, costs) for key, partition in partitions.items()
             for tr, val in partition]
    choices = {k: {m: np.empty((len(SEEDS), len(x)), dtype=int) for m in METHODS} for k in partitions}
    with ProcessPoolExecutor(max_workers=workers) as executor:
        for key, val, predictions in executor.map(run_fold, tasks):
            for method, out in predictions.items():
                choices[key][method][:, val] = out
    scores = {key: {method: [score(ids, groups, y, costs, row, base)
                             for row, base in zip(out, data['GO'])] for method, out in data.items()}
              for key, data in choices.items()}
    assert [r['first_hits'] for r in scores['original']['GO']] == [27, 27, 27, 27, 26, 24]
    return dict(partitions=list(partitions), seeds=list(SEEDS), scores=scores)


if __name__ == '__main__':
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--workers', type=int, default=4)
    args = parser.parse_args()
    print(json.dumps(main(args.workers), indent=2))
