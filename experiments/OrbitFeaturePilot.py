"""Small development-only diagnostic for M10. See notes/orbit-feature-pilot.md."""

import csv
from hashlib import sha256
import io
import json
from pathlib import Path
from random import Random
import sys

import numpy as np
from sklearn.ensemble import RandomForestClassifier

ROOT = Path(__file__).resolve().parents[1]
SNAPSHOT = ROOT / "results" / "orbit-feature-input.csv"
OPS = {"+": np.add, "-": np.subtract, "*": np.multiply, "min": np.minimum, "max": np.maximum}
SEED = 10017


def snapshot(run):
    """Project the local M10 study onto its labels, CPU times and G/O measurements."""
    def read(name):
        path = run / (name + ".json")
        data = path.read_bytes()
        if sha256(data).hexdigest() != manifest[path.name]:
            raise ValueError(f"modified {path.name}")
        return json.loads(data)

    manifest = json.loads((run / "complete.json").read_text())["sha256"]
    report = read("report")
    if report["phase"] != "development":
        raise ValueError("development data only")
    observations = read("features")["rows"]
    if [r["code"] for r in observations] != [r["code"] for r in report["rows"]]:
        raise ValueError("misaligned inputs")
    out = io.StringIO()
    writer = csv.writer(out, lineterminator="\n")
    keys = [(v, k) for v in "GO" for k in sorted(observations[0]["signals"][v])]
    writer.writerow(["code", "family", "C", "P", "cpu_C", "cpu_P"] + [v+"."+k for v, k in keys])
    for r, f in zip(report["rows"], observations):
        if r["split"] != "development" or any(r[m]["status"] not in ("checked", "exhausted") for m in "CP"):
            raise ValueError("need complete development outcomes")
        # With both orders fitting the clock, break score ties by faster
        # first order across training cases, exactly as in this M10 run.
        if r["C"]["seconds"] + r["P"]["seconds"] > report["budget_seconds"]:
            raise ValueError("the fixed-order tie rule needs both searches to fit")
        writer.writerow([r["code"], r["family"], *(int(r[m]["status"] == "checked") for m in "CP"),
                         r["C"]["seconds"], r["P"]["seconds"], *(f["signals"][v][k] for v, k in keys)])
    return out.getvalue()


def folds(groups):
    keys = sorted(set(groups), key=lambda k: sha256(f"{SEED}/{k}".encode()).digest())
    for i in range(5):
        held = set(keys[i::5])
        mask = np.array([k in held for k in groups])
        yield ~mask, mask


def predict(train, y, valid, forest_seed=SEED):
    active = np.ptp(train, axis=0) > 0
    probs = []
    for target in y.T:
        if len(set(target)) == 1:
            probs.append(np.full(len(valid), target[0]))
        else:
            model = RandomForestClassifier(n_estimators=32, max_depth=4, min_samples_leaf=2,
                                           n_jobs=1, random_state=forest_seed)
            model.fit(train[:, active], target)
            probs.append(model.predict_proba(valid[:, active])[:, 1])
    return np.column_stack(probs)


def residuals(x, y, groups):
    """Form the signed C-minus-P prediction errors entirely inside outer training."""
    scores = np.zeros_like(y, dtype=float)
    for tr, val in folds(groups):
        scores[val] = predict(x[tr], y[tr], x[val])
    error = (y[:, 0] - y[:, 1]) - (scores[:, 0] - scores[:, 1])
    return error - error.mean()


def value(g, x):
    # Four leaves and three binary operators. No access to IDs or proof data.
    a, op1, b, op, c, op2, d = g
    return OPS[op](OPS[op1](x[:, a], x[:, b]), OPS[op2](x[:, c], x[:, d]))


def display(g, names):
    def expr(a, op, b):
        if op in ("min", "max"):
            return f"{op}({a},{b})"
        return f"({a} {op} {b})"
    a, left, b, root, c, right, d = g
    return expr(expr(names[a], left, names[b]), root, expr(names[c], right, names[d]))


def cuts(x):
    """Partition up to monotone relabeling or reversal on the training rows."""
    values, ranks = np.unique(x, return_inverse=True)
    return min(ranks.tobytes(), (len(values)-1-ranks).tobytes())


def search(x, error, seed, evolve):
    """A matched random search starts with the same 16, then draws 48 fresh formulas."""
    rng = Random(seed)
    inputs = [i for i, v in enumerate(np.ptp(x, axis=0)) if v]
    pool = {}

    def gene(i):
        return rng.choice(tuple(OPS) if i % 2 else inputs)

    for step in range(4):
        parents = sorted(pool, key=pool.get, reverse=True)[:4]
        for _ in range(16):
            if evolve and parents:
                a, b = rng.sample(parents, 2)
                candidate = list(a[:4] + b[4:])
                j = rng.randrange(7)
                candidate[j] = gene(j)
                g = tuple(candidate)
            else:
                g = tuple(gene(i) for i in range(7))
            column = value(g, x)
            centered = column - column.mean()
            norm = np.linalg.norm(centered)
            if norm:
                pool[g] = abs(centered @ error) / norm
    return sorted(pool, key=pool.get, reverse=True)[:3]


def trial(labels, names, x, y, groups, costs):
    """Reuse the original five development folds. Only an outer training fold fits features."""
    columns, sensitivity, new_cuts = {}, {}, {}
    ties = np.empty(len(x), dtype=int)
    formulas = []
    for fold, (tr, val) in enumerate(folds(groups)):
        assert not set(groups[tr]).intersection(groups[val])
        train, valid = x[tr], x[val]
        # Savings in each order come from not needing the other method.
        ties[val] = int(np.argmax((y[tr] * costs[tr, ::-1]).sum(axis=0)))

        def measure(key, u, v):
            # The original diagnostic uses only SEED. For the follow-up,
            # keep every expression fixed and change only the final forest.
            for s in range(SEED, SEED + 6):
                p = predict(u, y[tr], v, s)
                if s == SEED:
                    columns.setdefault(key, np.empty_like(y, dtype=float))[val] = p
                else:
                    sensitivity.setdefault((key, s), np.empty_like(y, dtype=float))[val] = p

        measure("GO", train, valid)
        old = {cuts(xi) for xi in train.T}
        error = residuals(train, y[tr], groups[tr])
        for seed in range(5):
            for mode in ("random", "evolved"):
                key = f"{mode}-{seed}"
                chosen = search(train, error, 100*seed + fold, mode == "evolved")
                assert len(chosen) == 3
                formulas.append([key, fold, [display(g, names) for g in chosen]])

                def augment(z):
                    return np.column_stack([z] + [value(g, z) for g in chosen])

                combined = augment(train)
                new = {cuts(xi) for xi in combined[:, -3:].T} - old
                new_cuts.setdefault(key, []).append(len(new))
                measure(key, combined, augment(valid))
    exclusive = y.sum(axis=1) == 1
    families = sorted(set(groups[exclusive]))

    def score(p):
        selected = np.where(p[:, 0] == p[:, 1], ties, p.argmax(axis=1))
        hits = y[np.arange(len(x)), selected]
        return dict(first_hits=int(hits.sum()), exclusive=int(hits[exclusive].sum()),
                    family_accuracy=float(np.mean([hits[exclusive & (groups == k)].mean()
                                                   for k in families])),
                    brier=float(np.mean((p-y)**2)),
                    missed=labels[exclusive & (hits == 0)].tolist())

    results = {k: score(p) for k, p in columns.items()}
    check = {s: {k: score(sensitivity[k, s])["first_hits"] for k in columns}
             for s in range(SEED + 1, SEED + 6)}
    return {"summary": results, "forest_sensitivity": check,
            "distinct_new_training_orders": new_cuts, "formulas": formulas}


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--extract":
        sys.stdout.write(snapshot(Path(sys.argv[2])))
    elif len(sys.argv) == 1:
        with SNAPSHOT.open() as f:
            names, *rows = csv.reader(f)
        labels = np.array([int(r[0]) for r in rows])
        groups = np.array([r[1] for r in rows])
        data = np.array([r[2:] for r in rows], dtype=float)
        assert len(set(labels)) == 343 and len(set(groups)) == 139
        assert all(k.startswith(("G.", "O.")) for k in names[6:])
        print(json.dumps(trial(labels, names[6:], data[:, 4:], data[:, :2], groups, data[:, 2:4]),
                         indent=2))
    else:
        sys.exit("usage: OrbitFeaturePilot.py [--extract DEVELOPMENT_RUN]")
