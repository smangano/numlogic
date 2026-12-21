"""Reject repeated training-row orderings in the development-only feature pilot."""

import csv
from concurrent.futures import ProcessPoolExecutor
import json
from random import Random
import sys

import numpy as np
from scipy.stats import rankdata

from OrbitFeaturePilot import (
    OPS, ROOT, SEED, SNAPSHOT, cuts, display, folds, predict, residuals, search, value,
)


FOREST_SEEDS = range(SEED, SEED + 6)
SEARCH_SEEDS = range(5)
MAX_RANK_CORRELATION = 0.95


def novel_pool(x, error, seed, evolve):
    """Spend the same 64 proposals, retaining each genuinely new order once."""
    rng = Random(seed)
    inputs = [i for i, v in enumerate(np.ptp(x, axis=0)) if v]
    original = {cuts(xi) for xi in x.T}
    retained = set()
    pool = {}
    rejected = {"constant": 0, "original_order": 0, "repeated_order": 0}

    def gene(i):
        return rng.choice(tuple(OPS) if i % 2 else inputs)

    for _ in range(4):
        parents = sorted(pool, key=pool.get, reverse=True)[:4]
        for _ in range(16):
            if evolve and len(parents) >= 2:
                a, b = rng.sample(parents, 2)
                candidate = list(a[:4] + b[4:])
                j = rng.randrange(7)
                candidate[j] = gene(j)
                g = tuple(candidate)
            else:
                g = tuple(gene(i) for i in range(7))
            column = value(g, x)
            if np.ptp(column) == 0:
                rejected["constant"] += 1
                continue
            order = cuts(column)
            if order in original:
                rejected["original_order"] += 1
                continue
            if order in retained:
                rejected["repeated_order"] += 1
                continue
            retained.add(order)
            centered = column - column.mean()
            pool[g] = abs(centered @ error) / np.linalg.norm(centered)
    assert len(pool) + sum(rejected.values()) == 64
    return sorted(pool, key=pool.get, reverse=True), rejected


def rank_vectors(x):
    ranks = rankdata(x, axis=0)
    centered = ranks - ranks.mean(axis=0)
    norms = np.linalg.norm(centered, axis=0)
    active = norms > 0
    return centered[:, active] / norms[active]


def prune(pool, x):
    """Greedily accept up to three novel orders, avoiding near rank duplicates."""
    comparison = rank_vectors(x)
    chosen = []
    for g in pool:
        ranks = rank_vectors(value(g, x)[:, None])
        if np.any(np.abs(comparison.T @ ranks) > MAX_RANK_CORRELATION):
            continue
        chosen.append(g)
        comparison = np.column_stack([comparison, ranks])
        if len(chosen) == 3:
            break
    return chosen


def run_fold(args):
    fold, tr, val, names, x, y, groups, costs = args
    assert not set(groups[tr]).intersection(groups[val])
    train, valid = x[tr], x[val]
    ties = int(np.argmax((y[tr] * costs[tr, ::-1]).sum(axis=0)))
    error = residuals(train, y[tr], groups[tr])
    original_orders = {cuts(xi) for xi in train.T}
    predictions, records, fitted = {}, {}, {}

    def measure(key, chosen):
        fingerprint = tuple(chosen)
        if fingerprint not in fitted:
            def augment(z):
                return np.column_stack([z] + [value(g, z) for g in chosen])

            u, v = augment(train), augment(valid)
            fitted[fingerprint] = np.array([predict(u, y[tr], v, s) for s in FOREST_SEEDS])
        predictions[key] = fitted[fingerprint]
        new = {cuts(value(g, train)) for g in chosen} - original_orders
        records[key] = {"formulas": [display(g, names) for g in chosen],
                        "distinct_new_training_orders": len(new)}

    measure("GO", [])
    for seed in SEARCH_SEEDS:
        for mode in ("random", "evolved"):
            key = f"{mode}-{seed}"
            rng_seed = 100 * seed + fold
            evolve = mode == "evolved"
            measure(key, search(train, error, rng_seed, evolve))
            pool, rejected = novel_pool(train, error, rng_seed, evolve)
            filtered = f"filtered-{key}"
            pruned = f"pruned-{key}"
            measure(filtered, pool[:3])
            measure(pruned, prune(pool, train))
            for method in (filtered, pruned):
                assert records[method]["distinct_new_training_orders"] == len(records[method]["formulas"])
                records[method].update(retained_orders=len(pool), rejected_proposals=rejected)
    return val, ties, predictions, records


def score(p, baseline, y, groups, labels, ties):
    exclusive = y.sum(axis=1) == 1
    selected = np.where(p[:, 0] == p[:, 1], ties, p.argmax(axis=1))
    hits = y[np.arange(len(y)), selected]
    base_selected = np.where(baseline[:, 0] == baseline[:, 1], ties, baseline.argmax(axis=1))
    base_hits = y[np.arange(len(y)), base_selected]
    families = sorted(set(groups[exclusive]))
    return dict(first_hits=int(hits.sum()), exclusive=int(hits[exclusive].sum()),
                family_accuracy=float(np.mean([hits[exclusive & (groups == k)].mean()
                                               for k in families])),
                brier=float(np.mean((p-y)**2)),
                missed=labels[exclusive & (hits == 0)].tolist(),
                fixed_vs_GO=labels[hits > base_hits].tolist(),
                regressed_vs_GO=labels[hits < base_hits].tolist())


def trial(labels, names, x, y, groups, costs, workers):
    args = [(fold, tr, val, names, x, y, groups, costs)
            for fold, (tr, val) in enumerate(folds(groups))]
    ties = np.empty(len(x), dtype=int)
    predictions, records = {}, []

    def collect(results):
        for val, tie, p, record in results:
            ties[val] = tie
            records.append(record)
            for key, values in p.items():
                predictions.setdefault(key, np.empty((len(FOREST_SEEDS), len(x), 2)))[:, val, :] = values

    if workers == 1:
        collect(map(run_fold, args))
    else:
        with ProcessPoolExecutor(max_workers=workers) as executor:
            collect(executor.map(run_fold, args))

    scores = {key: {s: score(p[i], predictions["GO"][i], y, groups, labels, ties)
                    for i, s in enumerate(FOREST_SEEDS)}
              for key, p in predictions.items()}
    saved = json.loads((ROOT / "results" / "orbit-feature-pilot.json").read_text())
    for key, old_score in saved["summary"].items():
        assert all(scores[key][SEED][k] == v for k, v in old_score.items())
        for s in FOREST_SEEDS[1:]:
            assert scores[key][s]["first_hits"] == saved["forest_sensitivity"][str(s)][key]
    for key, fold, formulas in saved["formulas"]:
        assert formulas == records[fold][key]["formulas"]
    for key, counts in saved["distinct_new_training_orders"].items():
        assert [r[key]["distinct_new_training_orders"] for r in records] == counts
    return {"max_absolute_rank_correlation": MAX_RANK_CORRELATION,
            "scores": scores, "training_folds": records}


if __name__ == "__main__":
    if len(sys.argv) == 1:
        workers = 1
    elif len(sys.argv) == 3 and sys.argv[1] == "--workers":
        workers = int(sys.argv[2])
    else:
        sys.exit("usage: OrbitFeatureNovelty.py [--workers N]")
    with SNAPSHOT.open() as f:
        names, *rows = csv.reader(f)
    labels = np.array([int(r[0]) for r in rows])
    groups = np.array([r[1] for r in rows])
    data = np.array([r[2:] for r in rows], dtype=float)
    assert len(rows) == len(set(labels)) == 343 and len(set(groups)) == 139
    assert all(k.startswith(("G.", "O.")) for k in names[6:])
    print(json.dumps(trial(labels, names[6:], data[:, 4:], data[:, :2], groups, data[:, 2:4], workers),
                     indent=2))
