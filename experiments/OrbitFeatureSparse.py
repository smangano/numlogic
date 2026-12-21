"""Family-CV selection of small subsets of observed features, without constructed expressions."""

from concurrent.futures import ProcessPoolExecutor
import json
from random import Random

import numpy as np
from sklearn.linear_model import LogisticRegression
from sklearn.preprocessing import StandardScaler
from sklearn.tree import DecisionTreeClassifier

from OrbitFeatureObjective import SEEDS, family_weights, load, orders, score
from OrbitFeaturePartitions import PARTITION_SEEDS, alternate_folds
from OrbitFeaturePilot import folds, predict


def choice_probability(x, y, v, config):
    keep = y.sum(axis=1) == 1
    y = y[keep, 0]
    x = x[keep]
    active = np.ptp(x, axis=0) > 0
    if not active.any() or len(set(y)) == 1:
        return np.full(len(v), y.mean())
    x, v = x[:, active], v[:, active]
    if config == 'logistic':
        scaler = StandardScaler().fit(x)
        model = LogisticRegression(C=1.0, max_iter=1000).fit(scaler.transform(x), y)
        return model.predict_proba(scaler.transform(v))[:, 1]
    model = DecisionTreeClassifier(max_depth=int(config), min_samples_leaf=2,
                                   random_state=SEEDS[0]).fit(x, y)
    return model.predict_proba(v)[:, 1]


def run_fold(args):
    partition, f, tr, val, ids, groups, names, x, y, costs = args
    assert set(groups[tr]).isdisjoint(groups[val])
    a, b, labels, family = x[tr], x[val], y[tr], groups[tr]
    active = [i for i, d in enumerate(np.ptp(a, axis=0)) if d]
    tie = int(np.argmax((labels * costs[tr, ::-1]).sum(axis=0)))
    inner = list(folds(family))
    exclusive = labels.sum(axis=1) == 1
    weights = family_weights(family[exclusive])

    def validate(cols, model):
        z = a[:, cols]
        p = np.empty(len(a))
        for it, iv in inner:
            p[iv] = choice_probability(z[it], labels[it], z[iv], model)
        return float(np.average((p[exclusive] - labels[exclusive, 0]) ** 2, weights=weights))

    predictions = {}
    details = {}

    def measure(key, cols, model, inner_brier=None):
        p = choice_probability(a[:, cols], labels, b[:, cols], model)
        predictions[key] = orders(np.column_stack((p, 1 - p)), tie)
        details[key] = dict(features=[names[c] for c in cols], inner_brier=inner_brier)

    measure('logistic', active, 'logistic')
    measure('stump-all', active, '1')
    measure('depth2-all', active, '2')
    stump = min(active, key=lambda c: validate([c], '1'))
    measure('stump-nested', [stump], '1', validate([stump], '1'))
    cols = []
    subsets = []
    for n in range(1, 4):
        options = [(cols + [c], validate(cols + [c], 'logistic')) for c in active if c not in cols]
        cols, error = min(options, key=lambda row: row[1])
        subsets.append((cols, error))
        measure(f'forward-{n}', cols, 'logistic', error)
    cols, error = min(subsets, key=lambda row: row[1])
    measure('forward-nested', cols, 'logistic', error)
    for s in range(5):
        cols = Random(100 * s + f).sample(active, 3)
        measure(f'random3-{s}', cols, 'logistic')
    predictions['GO'] = orders(predict(a, labels, b, SEEDS[0]), tie)
    return partition, val, predictions, details


def main(workers, mode):
    ids, groups, names, x, y, costs = load()
    partitions = {'original': list(folds(groups))}
    if mode == 'alternate':
        partitions = {str(s): list(alternate_folds(groups, s)) for s in PARTITION_SEEDS}
    if mode == 'lofo':
        partitions = {'LOFO': [(groups != g, groups == g) for g in sorted(set(groups))]}
    tasks = [(key, f, tr, val, ids, groups, names, x, y, costs) for key, cv in partitions.items()
             for f, (tr, val) in enumerate(cv)]
    choices, records = {p: {} for p in partitions}, {p: [] for p in partitions}
    with ProcessPoolExecutor(max_workers=workers) as executor:
        for p, val, predictions, details in executor.map(run_fold, tasks):
            records[p].append(details)
            for method, out in predictions.items():
                choices[p].setdefault(method, np.empty(len(x), dtype=int))[val] = out
    scores = {p: {k: score(ids, groups, y, costs, out, v['GO']) for k, out in v.items()} for p, v in choices.items()}
    if mode == 'original':
        assert scores['original']['GO']['first_hits'] == 27
        assert scores['original']['logistic']['first_hits'] == 27
        return dict(scores=scores, folds=records)
    return dict(scores=scores, selected={p: [{k: v for k, v in r.items() if k in ('forward-nested', 'stump-nested')}
                                           for r in folds] for p, folds in records.items()})


if __name__ == '__main__':
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--workers', default=4, type=int)
    parser.add_argument('--mode', choices=('original', 'alternate', 'lofo'), default='original')
    args = parser.parse_args()
    print(json.dumps(main(args.workers, args.mode), indent=2))
