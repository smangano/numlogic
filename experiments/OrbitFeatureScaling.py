"""Construct features on a common training-fold scale, then fit the original forest."""

from concurrent.futures import ProcessPoolExecutor
import json

import numpy as np
from scipy.stats import rankdata
from sklearn.preprocessing import StandardScaler

from OrbitFeatureObjective import SEEDS, load, orders, score
from OrbitFeaturePilot import ROOT, cuts, display, folds, predict, residuals, search, value

SEARCH_SEEDS = range(5)


def percentile_scale(train, valid):
    """Midrank empirical CDF on training values, applied identically to held values."""
    sorted_train = np.sort(train, axis=0)
    tr = rankdata(train, axis=0) - 0.5
    values = []
    for j, col in enumerate(valid.T):
        left = np.searchsorted(sorted_train[:, j], col, side='left')
        right = np.searchsorted(sorted_train[:, j], col, side='right')
        values.append((left + right) / 2)
    return 2 * tr / len(train) - 1, 2 * np.column_stack(values) / len(train) - 1


def run_fold(args):
    fold, tr, val, names, x, y, groups, costs = args
    a, b = x[tr], x[val]
    assert set(groups[tr]).isdisjoint(groups[val])
    tie = int(np.argmax((y[tr] * costs[tr, ::-1]).sum(axis=0)))
    scaler = StandardScaler().fit(a)
    scaled = {'raw': (a, b), 'standard': (scaler.transform(a), scaler.transform(b)),
              'rank': percentile_scale(a, b)}
    error = residuals(a, y[tr], groups[tr])
    predictions, records = {}, {}
    original = {cuts(v) for v in a.T}

    def measure(key, train, valid, genes):
        u = np.column_stack([a] + [value(g, train) for g in genes])
        v = np.column_stack([b] + [value(g, valid) for g in genes])
        predictions[key] = np.array([orders(predict(u, y[tr], v, s), tie) for s in SEEDS])
        new_orders = {cuts(value(g, train)) for g in genes} - original
        records[key] = dict(formulas=[display(g, names) for g in genes], new_orders=len(new_orders))

    measure('GO', a, b, [])
    for scaling, (train, valid) in scaled.items():
        for s in SEARCH_SEEDS:
            for mode in ('random', 'evolved'):
                genes = search(train, error, s * 100 + fold, mode == 'evolved')
                measure(f'{scaling}-{mode}-{s}', train, valid, genes)
    return val, predictions, records


def main(workers):
    ids, groups, names, x, y, costs = load()
    args = [(f, tr, val, names, x, y, groups, costs) for f, (tr, val) in enumerate(folds(groups))]
    choices, records = {}, []
    with ProcessPoolExecutor(max_workers=workers) as executor:
        for val, predictions, rec in executor.map(run_fold, args):
            records.append(rec)
            for key, out in predictions.items():
                choices.setdefault(key, np.empty((len(SEEDS), len(x)), dtype=int))[:, val] = out
    scores = {key: [score(ids, groups, y, costs, row, base) for row, base in zip(out, choices['GO'])]
              for key, out in choices.items()}
    assert [r['first_hits'] for r in scores['GO']] == [27, 27, 27, 27, 26, 24]
    saved = json.loads((ROOT / 'results' / 'orbit-feature-pilot.json').read_text())
    for mode in ('random', 'evolved'):
        for s in SEARCH_SEEDS:
            old_key = f'{mode}-{s}'
            key = 'raw-' + old_key
            assert scores[key][0]['first_hits'] == saved['summary'][old_key]['first_hits']
            assert [r['first_hits'] for r in scores[key][1:]] == [saved['forest_sensitivity'][str(seed)][old_key] for seed in SEEDS[1:]]
            assert [r[key]['new_orders'] for r in records] == saved['distinct_new_training_orders'][old_key]
    return dict(search_seeds=list(SEARCH_SEEDS), forest_seeds=list(SEEDS), scores=scores, folds=records)


if __name__ == '__main__':
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--workers', default=4, type=int)
    args = parser.parse_args()
    print(json.dumps(main(args.workers), indent=2))
