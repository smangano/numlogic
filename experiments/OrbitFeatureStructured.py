"""Test a fixed candidate budget using the physical structure of G/O observations."""

from concurrent.futures import ProcessPoolExecutor
import json

import numpy as np
from sklearn.preprocessing import StandardScaler

from OrbitFeatureObjective import SEEDS, fit_method, load, orders, score
from OrbitFeatureNovelty import novel_pool
from OrbitFeaturePartitions import PARTITION_SEEDS, alternate_folds
from OrbitFeaturePilot import cuts, display, folds, residuals, value

SEARCH_SEEDS = range(5)
G_METRICS = ('cone_delta', 'first_flush_flips', 'new_top_flips', 'old_top_flips',
             'state_changes', 'state_delta')


def structured(x, names):
    columns = dict(zip(names, x.T))
    series = {m: np.column_stack([columns[f'G.n{n}_{m}'] for n in range(3, 8)]) for m in G_METRICS}
    for a, b in (('first_flush_flips', 'old_top_flips'), ('first_flush_flips', 'new_top_flips'),
                 ('old_top_flips', 'new_top_flips')):
        series[f'{a}-{b}'] = series[a] - series[b]
    out = {}
    for m, t in series.items():
        out[m + '.mean'] = t.mean(axis=1)
        out[m + '.slope'] = t @ np.arange(-2, 3) / 10
        out[m + '.range'] = np.ptp(t, axis=1)
        out[m + '.total_variation'] = abs(np.diff(t, axis=1)).sum(axis=1)
        out[m + '.curvature'] = np.mean(np.diff(t, n=2, axis=1) ** 2, axis=1)
        out[m + '.last_delta'] = t[:, -1] - t[:, -2]
    growth, shrink, peak, max_zero, mean_zero, distinct, repeated = [columns['O.' + k] for k in
        ('growth', 'shrink', 'peak_bits', 'max_zero_run', 'mean_longest_zero_run', 'distinct_mean', 'repeated')]
    out.update({'O.net_width_change_frequency': growth - shrink, 'O.width_change_frequency': growth + shrink,
                'O.peak_minus_max_zero': peak - max_zero, 'O.peak_minus_mean_zero': peak - mean_zero,
                'O.max_minus_mean_zero': max_zero - mean_zero, 'O.max_zero_over_peak_plus_one': max_zero / (peak + 1),
                'O.mean_zero_over_peak_plus_one': mean_zero / (peak + 1), 'O.distinct_times_repeated': distinct * repeated,
                'O.growth_times_repeated': growth * repeated, 'O.net_growth_times_repeated': (growth - shrink) * repeated})
    assert len(out) == 64
    return out


def select_structured(columns, x, error):
    seen = {cuts(c) for c in x.T}
    scores = {}
    for key, c in columns.items():
        order = cuts(c)
        if np.ptp(c) == 0 or order in seen:
            continue
        seen.add(order)
        centered = c - c.mean()
        scores[key] = abs(centered @ error) / np.linalg.norm(centered)
    return sorted(scores, key=scores.get, reverse=True)[:3], len(scores)


def run_fold(args):
    partition, f, tr, val, names, x, y, groups, costs = args
    a, b = x[tr], x[val]
    assert set(groups[tr]).isdisjoint(groups[val])
    tie = int(np.argmax((y[tr] * costs[tr, ::-1]).sum(axis=0)))
    scaler = StandardScaler().fit(a)
    u, v = scaler.transform(a), scaler.transform(b)
    error = residuals(a, y[tr], groups[tr])
    aa, bb = structured(a, names), structured(b, names)
    selected, n_unique = select_structured(aa, a, error)
    predictions = {}
    records = {'structured': dict(formulas=selected, retained_orders=n_unique)}

    def measure(key, method, new_a, new_b):
        train, valid = np.column_stack([a] + new_a), np.column_stack([b] + new_b)
        predictions[f'{method}-{key}'] = np.array([orders(fit_method(method, train, y[tr], groups[tr], costs[tr], valid, s), tie)
                                                   for s in SEEDS])

    for method in ('GO', 'pair'):
        measure('raw', method, [], [])
        measure('structured', method, [aa[k] for k in selected], [bb[k] for k in selected])
    for s in SEARCH_SEEDS:
        for mode in ('random', 'evolved'):
            key = f'{mode}-{s}'
            pool, rejected = novel_pool(u, error, 100 * s + f, mode == 'evolved')
            genes = pool[:3]
            records[key] = dict(formulas=[display(g, names) for g in genes], retained_orders=len(pool), rejected=rejected)
            for method in ('GO', 'pair'):
                measure(key, method, [value(g, u) for g in genes], [value(g, v) for g in genes])
    return partition, val, predictions, records


def main(workers, alternate):
    ids, groups, names, x, y, costs = load()
    partitions = {'original': list(folds(groups))}
    if alternate:
        partitions = {str(s): list(alternate_folds(groups, s)) for s in PARTITION_SEEDS}
    args = [(p, f, tr, val, names, x, y, groups, costs) for p, cv in partitions.items()
            for f, (tr, val) in enumerate(cv)]
    choices = {p: {} for p in partitions}
    records = {p: [] for p in partitions}
    with ProcessPoolExecutor(max_workers=workers) as executor:
        for p, val, predictions, rec in executor.map(run_fold, args):
            records[p].append(rec)
            for key, out in predictions.items():
                choices[p].setdefault(key, np.empty((len(SEEDS), len(x)), dtype=int))[:, val] = out
    scores = {p: {key: [score(ids, groups, y, costs, row, base) for row, base in zip(out, data[key.split('-')[0] + '-raw'])]
                  for key, out in data.items()} for p, data in choices.items()}
    if not alternate:
        assert [r['first_hits'] for r in scores['original']['GO-raw']] == [27, 27, 27, 27, 26, 24]
        assert [r['first_hits'] for r in scores['original']['pair-raw']] == [27, 27, 27, 27, 26, 27]
    if alternate:
        # Keep the full original-fold evidence. Partition sensitivity needs only paired scores.
        for data in scores.values():
            for runs in data.values():
                for run in runs:
                    run['fixes'] = len(run['fixes'])
                    run['regressions'] = len(run['regressions'])
        return dict(search_seeds=list(SEARCH_SEEDS), forest_seeds=list(SEEDS), scores=scores)
    return dict(search_seeds=list(SEARCH_SEEDS), forest_seeds=list(SEEDS), scores=scores, folds=records)


if __name__ == '__main__':
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--workers', default=4, type=int)
    parser.add_argument('--alternate', action='store_true')
    args = parser.parse_args()
    print(json.dumps(main(args.workers, args.alternate), indent=2))
