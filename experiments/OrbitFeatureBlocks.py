"""Compare prespecified G width blocks, ablations and compressed measurements."""

from concurrent.futures import ProcessPoolExecutor
import json

import numpy as np

from OrbitFeatureObjective import SEEDS, fit_method, load, orders, score
from OrbitFeatureNovelty import rank_vectors
from OrbitFeaturePartitions import PARTITION_SEEDS, alternate_folds
from OrbitFeaturePilot import cuts, folds
from OrbitFeatureStructured import G_METRICS


def views(names, train, valid):
    names = np.array(names)
    g = np.array([s.startswith('G.') for s in names])
    o = ~g
    data = {'raw': (train, valid), 'G': (train[:, g], valid[:, g]), 'O': (train[:, o], valid[:, o])}
    series = {}
    for metric in G_METRICS:
        mask = np.array([s.startswith('G.') and s.endswith('_' + metric) for s in names])
        a, b = train[:, mask], valid[:, mask]
        series[metric] = a, b
        data['O+' + metric] = (train[:, o | mask], valid[:, o | mask])
        data['minus-' + metric] = (train[:, ~mask], valid[:, ~mask])
    a, b = series['old_top_flips']
    data['old_top_only'] = (a, b)
    for i, width in enumerate(range(3, 8)):
        data[f'O+old_top_n{width}'] = (np.column_stack((train[:, o], a[:, i])), np.column_stack((valid[:, o], b[:, i])))
    data['O+old_top_mean'] = (np.column_stack((train[:, o], a.mean(axis=1))), np.column_stack((valid[:, o], b.mean(axis=1))))
    data['O+old_top_slope'] = (np.column_stack((train[:, o], a @ np.arange(-2, 3) / 10)),
                               np.column_stack((valid[:, o], b @ np.arange(-2, 3) / 10)))
    data['O+all_means'] = (np.column_stack([train[:, o]] + [a.mean(axis=1) for a, b in series.values()]),
                           np.column_stack([valid[:, o]] + [b.mean(axis=1) for a, b in series.values()]))
    last = np.array([s.startswith('G.n7_') for s in names])
    data['O+width7'] = (train[:, o | last], valid[:, o | last])
    # Unsupervised reductions fixed by the training rows alone.
    seen = set()
    unique = []
    for i, col in enumerate(train.T):
        c = cuts(col)
        if np.ptp(col) and c not in seen:
            seen.add(c)
            unique.append(i)
    data['unique-orders'] = (train[:, unique], valid[:, unique])
    rank = rank_vectors(train[:, unique])
    selected = []
    for i, r in enumerate(rank.T):
        if not selected or np.max(abs(rank[:, selected].T @ r)) <= 0.95:
            selected.append(i)
    idx = [unique[i] for i in selected]
    data['rank-pruned'] = (train[:, idx], valid[:, idx])
    return data


def run_fold(args):
    p, tr, val, names, x, y, groups, costs, logistic_only = args
    assert set(groups[tr]).isdisjoint(groups[val])
    tie = int(np.argmax((y[tr] * costs[tr, ::-1]).sum(axis=0)))
    data = views(names, x[tr], x[val])
    predictions = {}
    for key, (a, b) in data.items():
        for method in (('logistic',) if logistic_only else ('GO', 'logistic')):
            seeds = SEEDS if method == 'GO' else SEEDS[:1]
            predictions[f'{method}/{key}'] = np.array([orders(fit_method(method, a, y[tr], groups[tr], costs[tr], b, s), tie)
                                                         for s in seeds])
    return p, val, predictions, {key: a.shape[1] for key, (a, b) in data.items()}


def main(workers, mode, logistic_only):
    ids, groups, names, x, y, costs = load()
    partitions = {'original': list(folds(groups))}
    if mode == 'alternate':
        partitions = {str(s): list(alternate_folds(groups, s)) for s in PARTITION_SEEDS}
    if mode == 'lofo':
        partitions = {'LOFO': [(groups != g, groups == g) for g in sorted(set(groups))]}
    args = [(p, tr, val, names, x, y, groups, costs, logistic_only) for p, cv in partitions.items() for tr, val in cv]
    choices, sizes = {p: {} for p in partitions}, {p: [] for p in partitions}
    with ProcessPoolExecutor(max_workers=workers) as executor:
        for p, val, predictions, counts in executor.map(run_fold, args):
            sizes[p].append(counts)
            for key, out in predictions.items():
                choices[p].setdefault(key, np.empty((len(out), len(x)), dtype=int))[:, val] = out
    scores = {p: {method: [score(ids, groups, y, costs, row, base) for row, base in zip(out, result[method.split('/')[0] + '/raw'])]
                  for method, out in result.items()} for p, result in choices.items()}
    if mode == 'original':
        if not logistic_only:
            assert [r['first_hits'] for r in scores['original']['GO/raw']] == [27, 27, 27, 27, 26, 24]
        assert scores['original']['logistic/raw'][0]['first_hits'] == 27
    else:
        for result in scores.values():
            for runs in result.values():
                for run in runs:
                    run['fixes'] = len(run['fixes'])
                    run['regressions'] = len(run['regressions'])
    return dict(seeds=list(SEEDS), scores=scores, feature_counts=sizes)


if __name__ == '__main__':
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--workers', default=4, type=int)
    parser.add_argument('--mode', choices=('original', 'alternate', 'lofo'), default='original')
    parser.add_argument('--logistic-only', action='store_true')
    args = parser.parse_args()
    print(json.dumps(main(args.workers, args.mode, args.logistic_only), indent=2))
