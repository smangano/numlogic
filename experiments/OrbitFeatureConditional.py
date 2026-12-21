"""Compare all-row and pair-conditional feature search residual objectives."""

from concurrent.futures import ProcessPoolExecutor
import json
from random import Random

import numpy as np
from sklearn.preprocessing import StandardScaler

from OrbitFeatureObjective import SEEDS, family_weights, fit_method, load, orders, score
from OrbitFeaturePilot import OPS, display, folds, residuals, search, value

SEARCH_SEEDS = range(5)


def conditional_residual(x, y, groups, costs):
    prediction = np.zeros(len(x))
    for tr, val in folds(groups):
        prediction[val] = fit_method('pair', x[tr], y[tr], groups[tr], costs[tr], x[val], SEEDS[0])[:, 0]
    return y[:, 0] - prediction


def weighted_search(x, error, weights, seed, evolve):
    rng = Random(seed)
    active = [i for i, v in enumerate(np.ptp(x, axis=0)) if v]
    pool = {}
    error = error - np.average(error, weights=weights)

    def gene(i):
        return rng.choice(tuple(OPS) if i % 2 else active)

    for _ in range(4):
        parents = sorted(pool, key=pool.get, reverse=True)[:4]
        for _ in range(16):
            if evolve and len(parents) >= 2:
                a, b = rng.sample(parents, 2)
                g = list(a[:4] + b[4:])
                j = rng.randrange(7)
                g[j] = gene(j)
                g = tuple(g)
            else:
                g = tuple(gene(i) for i in range(7))
            col = value(g, x)
            col = col - np.average(col, weights=weights)
            norm = np.sqrt(weights @ (col ** 2))
            if norm > 0:
                pool[g] = abs((weights * col) @ error) / norm
    return sorted(pool, key=pool.get, reverse=True)[:3]


def run_fold(args):
    fold, tr, val, names, x, y, groups, costs = args
    train, valid = x[tr], x[val]
    assert set(groups[tr]).isdisjoint(groups[val])
    tie = int(np.argmax((y[tr] * costs[tr, ::-1]).sum(axis=0)))
    scaler = StandardScaler().fit(train)
    a, b = scaler.transform(train), scaler.transform(valid)
    error = residuals(train, y[tr], groups[tr])
    pair_error = conditional_residual(train, y[tr], groups[tr], costs[tr])
    exclusive = y[tr].sum(axis=1) == 1
    unweighted = exclusive.astype(float)
    family = unweighted.copy()
    family[exclusive] = family_weights(groups[tr][exclusive])
    predictions, records = {}, {}

    def measure(key, method, genes):
        u = np.column_stack([train] + [value(g, a) for g in genes])
        v = np.column_stack([valid] + [value(g, b) for g in genes])
        predictions[key] = np.array([orders(fit_method(method, u, y[tr], groups[tr], costs[tr], v, s), tie)
                                     for s in SEEDS])
        records[key] = [display(g, names) for g in genes]

    for method in ('GO', 'pair'):
        measure(method, method, [])
    for s in SEARCH_SEEDS:
        seed = 100 * s + fold
        for mode in ('random', 'evolved'):
            evolve = mode == 'evolved'
            chosen = {'all': search(a, error, seed, evolve),
                      'exclusive': weighted_search(a, pair_error, unweighted, seed, evolve),
                      'family': weighted_search(a, pair_error, family, seed, evolve)}
            for objective, genes in chosen.items():
                for method in ('GO', 'pair'):
                    measure(f'{method}-{objective}-{mode}-{s}', method, genes)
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
    scores = {key: [score(ids, groups, y, costs, row, base) for row, base in zip(out, choices[key.split('-')[0]])]
              for key, out in choices.items()}
    assert [r['first_hits'] for r in scores['GO']] == [27, 27, 27, 27, 26, 24]
    assert [r['first_hits'] for r in scores['pair']] == [27, 27, 27, 27, 26, 27]
    return dict(search_seeds=list(SEARCH_SEEDS), forest_seeds=list(SEEDS), scores=scores, folds=records)


if __name__ == '__main__':
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--workers', default=4, type=int)
    args = parser.parse_args()
    print(json.dumps(main(args.workers), indent=2))
