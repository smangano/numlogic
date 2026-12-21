"""Local proof order models with training-only group-aware neighbor selection."""

from concurrent.futures import ProcessPoolExecutor
import json
from itertools import product

import numpy as np
from sklearn.preprocessing import StandardScaler

from OrbitFeatureObjective import SEEDS, family_weights, load, orders, score
from OrbitFeaturePartitions import PARTITION_SEEDS, alternate_folds
from OrbitFeaturePilot import folds, predict

METRICS = ('standard', 'balanced', 'argosmart')
NEIGHBORS = ('all', 'exclusive', 'family')
K = (1, 3, 5)
CONFIGS = tuple(product(METRICS, NEIGHBORS, K))


def distances(train, valid, names, metric):
    active = np.ptp(train, axis=0) > 0
    a, b = train[:, active], valid[:, active]
    if metric == 'argosmart':
        assert a.min() >= 0 and b.min() >= 0
        return np.sum(abs(a[None, :, :] - b[:, None, :]) / (np.sqrt(a[None, :, :] * b[:, None, :]) + 1), axis=2)
    scaler = StandardScaler().fit(a)
    a, b = scaler.transform(a), scaler.transform(b)
    sq = (a[None, :, :] - b[:, None, :]) ** 2
    if metric == 'balanced':
        g = np.array([name.startswith('G.') for name in names])[active]
        return (sq[:, :, g].mean(axis=2) + sq[:, :, ~g].mean(axis=2)) / 2
    return sq.mean(axis=2)


def neighbor_scores(train, y, groups, valid, names):
    exclusive = y.sum(axis=1) == 1
    targets = y[:, 0] - y[:, 1]
    out = {}
    for metric in METRICS:
        d = distances(train, valid, names, metric)
        for mode in NEIGHBORS:
            if mode == 'all':
                dist = d
                values = np.broadcast_to(targets, d.shape)
            else:
                dist = d[:, exclusive]
                values = np.broadcast_to(targets[exclusive], dist.shape)
                if mode == 'family':
                    # A family contributes its nearest exclusive row(s), then one vote.
                    g = groups[exclusive]
                    fd, fv = [], []
                    for key in sorted(set(g)):
                        mask = g == key
                        gd, gv = dist[:, mask], values[:, mask]
                        closest = gd.min(axis=1)
                        matches = gd == closest[:, None]
                        fd.append(closest)
                        fv.append((gv * matches).sum(axis=1) / matches.sum(axis=1))
                    dist, values = np.column_stack(fd), np.column_stack(fv)
            for k in K:
                i = min(k, dist.shape[1]) - 1
                kth = np.partition(dist, i, axis=1)[:, i]
                mask = dist <= kth[:, None]
                out[metric, mode, k] = (values * mask).sum(axis=1) / mask.sum(axis=1)
    return out


def run_fold(args):
    key, tr, val, ids, groups, names, x, y, costs = args
    assert set(groups[tr]).isdisjoint(groups[val])
    train, labels, families = x[tr], y[tr], groups[tr]
    train_costs = costs[tr]
    tie = int(np.argmax((labels * train_costs[:, ::-1]).sum(axis=0)))
    exclusive = labels.sum(axis=1) == 1
    weight = family_weights(families[exclusive])
    inner = {c: np.empty(len(train)) for c in CONFIGS}
    # Hyperparameter selection exclusively inside the outer training families.
    for it, iv in folds(families):
        out = neighbor_scores(train[it], labels[it], families[it], train[iv], names)
        for c, d in out.items():
            inner[c][iv] = (1 + d) / 2
    brier = {c: np.average((p[exclusive] - labels[exclusive, 0]) ** 2, weights=weight) for c, p in inner.items()}
    best = min(CONFIGS, key=brier.get)
    d = neighbor_scores(train, labels, families, x[val], names)
    predictions = {c: orders(np.column_stack((margin, np.zeros(len(margin)))), tie) for c, margin in d.items()}
    predictions['nested'] = predictions[best]
    predictions['GO'] = orders(predict(train, labels, x[val], SEEDS[0]), tie)
    return key, val, predictions, best


def main(workers):
    ids, groups, names, x, y, costs = load()
    partitions = {'original': list(folds(groups))}
    partitions.update({str(s): list(alternate_folds(groups, s)) for s in PARTITION_SEEDS})
    partitions['LOFO'] = [(groups != g, groups == g) for g in sorted(set(groups))]
    tasks = [(key, tr, val, ids, groups, names, x, y, costs) for key, partition in partitions.items()
             for tr, val in partition]
    methods = CONFIGS + ('nested', 'GO')
    choices = {k: {m: np.empty(len(x), dtype=int) for m in methods} for k in partitions}
    selected = {k: [] for k in partitions}
    with ProcessPoolExecutor(max_workers=workers) as executor:
        for key, val, predictions, best in executor.map(run_fold, tasks):
            selected[key].append(best)
            for c, out in predictions.items():
                choices[key][c][val] = out
    scores = {key: {'/'.join(map(str, method)) if isinstance(method, tuple) else method:
                    score(ids, groups, y, costs, out, data['GO']) for method, out in data.items()}
              for key, data in choices.items()}
    assert scores['original']['GO']['first_hits'] == 27
    return dict(seeds=list(PARTITION_SEEDS), scores=scores, nested_choices=selected)


if __name__ == '__main__':
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--workers', default=4, type=int)
    args = parser.parse_args()
    print(json.dumps(main(args.workers), indent=2))
