"""Local per-method predictors and grouped validation for M10."""

from collections import defaultdict
from hashlib import sha256
from pathlib import Path
from random import Random
from time import process_time

from .proof_data import METHODS, VIEWS, validate_labels

SEED = 10017


def model_version(ensembles):
    from . import proof_policy
    version = {"source": sha256(Path(__file__).read_bytes()).hexdigest(),
               "policy": sha256(Path(proof_policy.__file__).read_bytes()).hexdigest(), "seed": SEED}
    if ensembles:
        try:
            import sklearn
            from sklearn import ensemble
        except ImportError as exc:
            raise ValueError("install scikit-learn to use --ensembles") from exc
        version["sklearn"] = sklearn.__version__
    return version


def tree(X, y, weights, depth=3):
    """Binary CART, weighted Gini, min leaf 2, stable first split on equal gain."""
    def build(ids, levels):
        total = sum(weights[i] for i in ids)
        hits = sum(weights[i]*y[i] for i in ids)
        leaf = hits/total
        if levels == 0 or len(ids) < 4 or leaf in (0, 1):
            return leaf
        best, split = hits**2 / total, None
        for j in range(len(X[0])):
            order = sorted(ids, key=lambda i: X[i][j])
            left = pos = 0.0
            for k, i in enumerate(order[:-2], 1):
                left += weights[i]
                pos += weights[i]*y[i]
                if k < 2 or X[i][j] == X[order[k]][j]:
                    continue
                gain = pos**2/left + (hits-pos)**2/(total-left)
                if gain > best + 1e-12:
                    best = gain
                    split = j, (X[i][j] + X[order[k]][j])/2, order[:k], order[k:]
        if not split:
            return leaf
        j, threshold, a, b = split
        return j, threshold, build(a, levels-1), build(b, levels-1)

    return build(list(range(len(y))), depth)


def _score(model, row):
    while isinstance(model, tuple):
        j, threshold, left, right = model
        model = left if row[j] <= threshold else right
    return model


def _fit(name, X, y, weights):
    if name == "tree" or len(set(y)) == 1 or not X[0]:
        model = tree(X, y, weights)
        return lambda xs: [_score(model, x) for x in xs]
    from sklearn.ensemble import GradientBoostingClassifier, RandomForestClassifier
    if name == "forest":
        learner = RandomForestClassifier(n_estimators=32, max_depth=4, min_samples_leaf=2,
                                         n_jobs=1, random_state=SEED)
    elif name == "boost":
        learner = GradientBoostingClassifier(n_estimators=24, max_depth=2, min_samples_leaf=2,
                                             random_state=SEED)
    else:
        raise ValueError("unknown model")
    learner.fit(X, y, sample_weight=weights)
    return lambda xs: learner.predict_proba(xs)[:, 1].tolist()


def _matrix(train, view):
    # Train only on features with a nonconstant value in this fold.
    fields = [(v, k) for v in view for k in sorted(train[0]["signals"][v])
              if len({r["signals"][v][k] for r in train}) > 1]
    return lambda row: [row["signals"][v][k] for v, k in fields]


def _hit(row, m):
    return int(row[m]["status"] == "checked")


def _classify(train, test, view, name, budget, tie):
    """Rows in test carry only identities, signals and costs."""
    pair = view in ("R", "K")
    get = _matrix(train, view)
    X = list(map(get, train))
    if pair:
        # Loss for selecting a miss is one full allowance. For two proofs
        # prefer the faster one. Ignore exact ties only during pair training.
        losses = [[r[m]["seconds"] if _hit(r, m) else budget for m in METHODS] for r in train]
        examples = [(x, int(c < p), abs(c-p)) for x, (c, p) in zip(X, losses) if c != p]
        if examples:
            xx, yy, ww = zip(*examples)
            models = {"C": _fit("tree", xx, yy, ww)}
        else:
            models = {"C": lambda xs: [0.5]*len(xs)}
    else:
        models = {m: _fit(name, X, [_hit(r, m) for r in train], [1]*len(train)) for m in METHODS}

    started = process_time()
    xs = list(map(get, test))
    c = models["C"](xs)
    p = [1-v for v in c] if pair else models["P"](xs)
    choices = [{"C": a, "P": b, "first": "C" if a > b else "P" if b > a else tie}
               for a, b in zip(c, p)]
    per_call = (process_time() - started)/len(xs)
    for item, row in zip(choices, test):
        item["seconds"] = per_call + sum(row["costs"][v] for v in view)
    return choices


def folds(rows):
    """Whole families in one of five validation folds, independent of labels."""
    families = sorted({r["family"] for r in rows},
                      key=lambda k: sha256(f"{SEED}/{k}".encode()).digest())
    if len(families) < 2:
        raise ValueError("at least two families needed for training")
    for i in range(min(5, len(families))):
        held = set(families[i::5])
        yield ([r for r in rows if r["family"] not in held],
               [r for r in rows if r["family"] in held])


def _predict(train, test, learners, budget, shuffle=False):
    from .proof_policy import best_order

    if {r["family"] for r in train} & {r["family"] for r in test}:
        raise ValueError("family split across training and validation")
    if shuffle:
        labels = [{m: row[m] for m in METHODS} for row in train]
        Random(SEED).shuffle(labels)
        train = [dict(r, **lab) for r, lab in zip(train, labels)]
    tie = best_order(train, budget)
    masked = [{k: r[k] for k in ("signals", "costs")} for r in test]
    result = defaultdict(dict)
    for view, name in learners.items():
        for r, pred in zip(test, _classify(train, masked, view, name, budget, tie)):
            result[r["code"]][view] = pred
    return result


def _brier(rows, pred, view):
    return sum((_hit(r, m)-pred[r["code"]][view][m])**2 for r in rows for m in METHODS)/(2*len(rows))


def _development(rows, budget, ensembles):
    names = ["tree", "forest", "boost"] if ensembles else ["tree"]
    results, losses = {}, {}
    for name in names:
        by_code = {}
        for train, valid in folds(rows):
            by_code.update(_predict(train, valid, dict.fromkeys(VIEWS, name), budget))
        results[name] = by_code
        losses[name] = {v: _brier(rows, by_code, v) for v in VIEWS}
    choices = {v: min(names, key=lambda n: losses[n][v]) for v in VIEWS}
    selected = {r["code"]: {v: results[name][r["code"]][v] for v, name in choices.items()} for r in rows}
    for train, valid in folds(rows):
        pair = _predict(train, valid, {"R": "tree", "K": "tree"}, budget)
        shuffled = _predict(train, valid, {"GBO": choices["GBO"]}, budget, shuffle=True)
        for code, scores in pair.items():
            selected[code].update(scores, shuffled=shuffled[code]["GBO"])
    return selected, {"version": model_version(ensembles), "learners": choices,
                      "fold_brier": losses, "shuffle_brier": _brier(rows, selected, "shuffled")}


def validate_lock(locked, ensembles):
    from .proof_policy import BASELINES
    options = {"tree", "forest", "boost"} if ensembles else {"tree"}
    if (not isinstance(locked, dict) or locked.get("version") != model_version(ensembles)
            or locked.get("baseline") not in BASELINES
            or not isinstance(locked.get("learners"), dict)
            or set(locked["learners"]) != set(VIEWS)
            or not set(locked["learners"].values()) <= options):
        raise ValueError("incomplete or incompatible development selection")


def compare(rows, budget, ensembles, *, training=None, locked=None):
    from .proof_policy import evaluate

    if not rows:
        raise ValueError("no eligible scanners for prediction")
    validate_labels(rows, budget)
    rows = sorted(rows, key=lambda r: r["code"])
    start = process_time()
    if training is None:
        if any(r["split"] != "development" for r in rows):
            raise ValueError("fit on development only")
        pred, selection = _development(rows, budget, ensembles)
    else:
        validate_lock(locked, ensembles)
        validate_labels(training + rows, budget)
        if (not locked or any(r["split"] != "development" for r in training)
                or any(r["split"] != "evaluation" for r in rows)):
            raise ValueError("invalid evaluation split or missing selection")
        selection = dict(locked)
        # Fit only the frozen choices on the complete development data.
        pred = _predict(sorted(training, key=lambda r: r["code"]), rows,
                        {**selection["learners"], "R": "tree", "K": "tree"}, budget)
    seconds = process_time() - start
    scores = evaluate(rows, pred, budget, selection.get("baseline"))
    if training is None:
        selection["baseline"] = scores["comparison"]["baseline"]
    scores["training_seconds"] = seconds
    predictions = [{**{k: r[k] for k in ("code", "split", "family")},
                    "views": {v: pred[r["code"]][v] for v in VIEWS}} for r in rows]
    return predictions, selection, scores
