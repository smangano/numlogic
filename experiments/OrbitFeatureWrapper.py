"""Matched random and evolutionary wrapper search using family-fold validation."""

from concurrent.futures import ProcessPoolExecutor
import json
from random import Random

import numpy as np

from OrbitFeatureObjective import load, family_weights, fit_method, orders, score, SEEDS
from OrbitFeaturePilot import OPS, display, folds, residuals, search, value

SEARCH_SEEDS = range(5)


def wrapper(train, y, groups, costs, seed, evolve):
    rng = Random(seed)
    active = [i for i, v in enumerate(np.ptp(train, axis=0)) if v]
    inner = list(folds(groups))
    exclusive = y.sum(axis=1) == 1
    weights = family_weights(groups[exclusive])
    scores = {}
    attempted = set()

    def gene(i):
        return rng.choice(tuple(OPS) if i % 2 else active)

    def fitness(col):
        augmented = np.column_stack((train, col))
        prediction = np.zeros(len(train))
        for tr, val in inner:
            assert set(groups[tr]).isdisjoint(groups[val])
            prediction[val] = fit_method('logistic', augmented[tr], y[tr], groups[tr], costs[tr],
                                         augmented[val], SEEDS[0])[:, 0]
        # Family-balanced conditional Brier; no outer validation label enters fitness.
        return float(np.average((prediction[exclusive] - y[exclusive, 0]) ** 2, weights=weights))

    for _ in range(4):
        parents = sorted(scores, key=scores.get)[:4]
        for _ in range(16):
            if evolve and len(parents) >= 2:
                a, b = rng.sample(parents, 2)
                g = list(a[:4] + b[4:])
                j = rng.randrange(7)
                g[j] = gene(j)
                g = tuple(g)
            else:
                g = tuple(gene(i) for i in range(7))
            if g in attempted:
                continue
            attempted.add(g)
            col = value(g, train)
            if np.ptp(col) > 0:
                scores[g] = fitness(col)
    ranked = sorted(scores, key=scores.get)
    return ranked, scores


def run_fold(args):
    fold, tr, val, names, x, y, groups, costs = args
    train = x[tr]
    valid = x[val]
    assert set(groups[tr]).isdisjoint(groups[val])
    tie = int(np.argmax((y[tr] * costs[tr, ::-1]).sum(axis=0)))
    predictions = {}
    details = {}

    def measure(key, method, genes):
        a = np.column_stack([train] + [value(g, train) for g in genes])
        b = np.column_stack([valid] + [value(g, valid) for g in genes])
        seeds = SEEDS if method == 'GO' else SEEDS[:1]
        predictions[key] = np.array([orders(fit_method(method, a, y[tr], groups[tr], costs[tr], b, s), tie)
                                     for s in seeds])
        details[key] = dict(formulas=[display(g, names) for g in genes])

    measure('GO', 'GO', [])
    measure('logistic', 'logistic', [])
    error = residuals(train, y[tr], groups[tr])
    for s in SEARCH_SEEDS:
        for mode in ('random', 'evolved'):
            seed = 100 * s + fold
            ranked, fit = wrapper(train, y[tr], groups[tr], costs[tr], seed, mode == 'evolved')
            for n in (1, 3):
                key = f'wrapper-{mode}-{s}-{n}'
                measure(key, 'logistic', ranked[:n])
                details[key].update(inner_brier=[fit[g] for g in ranked[:n]], fitted=len(fit))
            residual_genes = search(train, error, seed, mode == 'evolved')
            measure(f'residual-{mode}-{s}-3', 'logistic', residual_genes)
    return val, predictions, details


def main(workers):
    ids, groups, names, x, y, costs = load()
    args = [(f, tr, val, names, x, y, groups, costs) for f, (tr, val) in enumerate(folds(groups))]
    choices, details = {}, []
    with ProcessPoolExecutor(max_workers=workers) as executor:
        for val, predictions, record in executor.map(run_fold, args):
            details.append(record)
            for key, values in predictions.items():
                choices.setdefault(key, np.empty((len(values), len(x)), dtype=int))[:, val] = values
    scores = {key: [score(ids, groups, y, costs, row, choices['GO'][i]) for i, row in enumerate(values)]
              for key, values in choices.items()}
    assert [r['first_hits'] for r in scores['GO']] == [27, 27, 27, 27, 26, 24]
    assert scores['logistic'][0]['first_hits'] == 27
    return dict(search_seeds=list(SEARCH_SEEDS), scores=scores, folds=details)


if __name__ == '__main__':
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--workers', default=2, type=int)
    args = parser.parse_args()
    print(json.dumps(main(args.workers), indent=2))
