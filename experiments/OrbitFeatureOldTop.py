"""Compare single and multiple G old-top widths without orbit features."""

import json

import numpy as np

from OrbitFeatureObjective import SEEDS, fit_method, load, orders, score
from OrbitFeaturePartitions import PARTITION_SEEDS, alternate_folds
from OrbitFeaturePilot import folds


def main():
    ids, groups, names, x, y, costs = load()
    cols = [i for i, name in enumerate(names) if name.endswith('old_top_flips')]
    views = {'all': x[:, cols], 'mean': x[:, cols].mean(axis=1)[:, None]}
    views.update({names[i]: x[:, i, None] for i in cols})
    partitions = {'original': list(folds(groups))}
    partitions.update({str(s): list(alternate_folds(groups, s)) for s in PARTITION_SEEDS})
    partitions['LOFO'] = [(groups != g, groups == g) for g in sorted(set(groups))]
    results = {}
    for key, cv in partitions.items():
        choices = {m: np.empty(len(x), dtype=int) for m in views}
        for tr, val in cv:
            assert set(groups[tr]).isdisjoint(groups[val])
            tie = int(np.argmax((y[tr] * costs[tr, ::-1]).sum(axis=0)))
            for m, a in views.items():
                p = fit_method('logistic', a[tr], y[tr], groups[tr], costs[tr], a[val], SEEDS[0])
                choices[m][val] = orders(p, tie)
        results[key] = {m: score(ids, groups, y, costs, pred, choices['all']) for m, pred in choices.items()}
    return results


if __name__ == '__main__':
    print(json.dumps(main(), indent=2))
