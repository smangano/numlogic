"""Development-only comparison of alternative proof order objectives."""

import csv
import json

import numpy as np
from sklearn.ensemble import RandomForestClassifier, RandomForestRegressor
from sklearn.linear_model import LogisticRegression
from sklearn.preprocessing import StandardScaler

from OrbitFeaturePilot import SEED, SNAPSHOT, folds, predict

SEEDS = range(SEED, SEED + 6)


def load():
    with SNAPSHOT.open() as f:
        names, *rows = csv.reader(f)
    ids = np.array([int(r[0]) for r in rows])
    groups = np.array([r[1] for r in rows])
    data = np.array([r[2:] for r in rows], dtype=float)
    assert len(set(ids)) == 343 and len(set(groups)) == 139
    assert all(k.startswith(('G.', 'O.')) for k in names[6:])
    return ids, groups, names[6:], data[:, 4:], data[:, :2], data[:, 2:4]


def family_weights(groups):
    unique, inverse, counts = np.unique(groups, return_inverse=True, return_counts=True)
    return len(groups) / len(unique) / counts[inverse]


def orders(p, tie):
    return np.where(p[:, 0] == p[:, 1], tie, p.argmax(axis=1))


def score(ids, groups, y, costs, choices, baseline):
    exclusive = y.sum(axis=1) == 1
    hits = y[np.arange(len(y)), choices]
    before = y[np.arange(len(y)), baseline]
    weight = family_weights(groups[exclusive])
    # If the first proof succeeds, the fallback CPU time is saved.
    # This metric excludes feature/evaluation costs and assumes both fit, as in M10.
    saved = hits * costs[np.arange(len(y)), 1 - choices]
    return {'first_hits': int(hits.sum()), 'family_accuracy': float(hits[exclusive] @ weight / len(weight)),
            'saved_cpu': float(saved.sum()), 'fixes': ids[hits > before].tolist(),
            'regressions': ids[hits < before].tolist()}


def fit_method(method, train, y, groups, costs, valid, seed):
    active = np.ptp(train, axis=0) > 0
    train, valid = train[:, active], valid[:, active]
    if method == 'GO':
        return predict(train, y, valid, seed)
    options = dict(n_estimators=32, max_depth=4, min_samples_leaf=2,
                   n_jobs=1, random_state=seed)
    exclusive = y.sum(axis=1) == 1
    if method.startswith('difference'):
        # The target is the improvement in first-hit probability from selecting C.
        target = y[:, 0] - y[:, 1]
        sample = family_weights(groups) if method.endswith('family') else None
        model = RandomForestRegressor(**options).fit(train, target, sample_weight=sample)
        d = model.predict(valid)
        return np.column_stack((d, np.zeros(len(valid))))
    if method == 'time-pair':
        # Pairwise selector minimizing avoidable CPU time, including the one both-hit case.
        savings = y * costs[:, ::-1]
        difference = savings[:, 0] - savings[:, 1]
        retain = difference != 0
        sample = np.abs(difference[retain])
        sample /= sample.mean()
        target = (difference[retain] > 0).astype(int)
    else:
        retain = exclusive
        target = y[retain, 0].astype(int)
        sample = family_weights(groups[retain]) if method.endswith('family') else None
    if method.startswith('logistic'):
        scaler = StandardScaler().fit(train[retain])
        model = LogisticRegression(C=1.0, max_iter=1000).fit(scaler.transform(train[retain]), target,
                                                             sample_weight=sample)
        p = model.predict_proba(scaler.transform(valid))[:, 1]
    else:
        model = RandomForestClassifier(**options).fit(train[retain], target, sample_weight=sample)
        p = model.predict_proba(valid)[:, list(model.classes_).index(1)]
    return np.column_stack((p, 1 - p))


def main():
    ids, groups, names, x, y, costs = load()
    methods = ('GO', 'difference', 'difference-family', 'pair', 'pair-family',
               'logistic', 'logistic-family', 'time-pair')
    choices = {k: np.empty((len(SEEDS), len(x)), dtype=int) for k in methods}
    for tr, val in folds(groups):
        assert set(groups[tr]).isdisjoint(groups[val])
        tie = int(np.argmax((y[tr] * costs[tr, ::-1]).sum(axis=0)))
        for method in methods:
            for i, seed in enumerate(SEEDS):
                p = fit_method(method, x[tr], y[tr], groups[tr], costs[tr], x[val], seed)
                choices[method][i, val] = orders(p, tie)
    scores = {method: [score(ids, groups, y, costs, row, base)
                       for row, base in zip(choices[method], choices['GO'])] for method in methods}
    assert [r['first_hits'] for r in scores['GO']] == [27, 27, 27, 27, 26, 24]
    return dict(seeds=list(SEEDS), scores=scores,
                fixed={m: score(ids, groups, y, costs, np.full(len(x), i), choices['GO'][0])
                       for i, m in enumerate('CP')})


if __name__ == '__main__':
    print(json.dumps(main(), indent=2))
