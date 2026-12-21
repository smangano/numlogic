"""Replay schedules against independently timed searches under one shared allowance."""

from collections import defaultdict
from random import Random
from statistics import mean

from .proof_data import METHODS, VIEWS, overlap

FIXED = {f"{m}-{int(100*s)}": (m, s) for m in METHODS for s in (1, 0.25, 0.5, 0.75)}
BASELINES = (*FIXED, "random", "flush", "growth", "R", "K")


def simulate(row, budget, first, overhead=0.0, share=1.0):
    """A timeout consumes the remaining slice. Unspent time passes to the fallback."""
    elapsed = min(overhead, budget)
    for i, method in enumerate((first, "P" if first == "C" else "C")):
        limit = min(budget - elapsed, budget*share if i == 0 else budget)
        if limit <= 0:
            break
        attempt = row[method]
        cost = attempt["seconds"]
        elapsed += limit if attempt["status"] == "timeout" else min(cost, limit)
        if attempt["status"] == "checked" and cost <= limit:
            return 1, elapsed, int(i == 0)
    return 0, elapsed, 0


def _quality(outcomes):
    return sum(a for a, _, _ in outcomes), -sum(b for _, b, _ in outcomes)


def best_order(rows, budget):
    return max(METHODS, key=lambda m: _quality([simulate(r, budget, m) for r in rows]))


def _paired(rows, wins, baseline):
    diff = defaultdict(list)
    for row, a, b in zip(rows, wins, baseline):
        diff[row["family"]].append(a[0] - b[0])
    groups = [(sum(d), len(d)) for d in diff.values()]
    total, n = sum(x for x, _ in groups), len(rows)
    rng = Random(173)
    boot = []
    for _ in range(1000):
        sample = rng.choices(groups, k=len(groups))
        boot.append(sum(v for v, _ in sample) / sum(k for _, k in sample))
    boot.sort()
    return {"difference": total/n, "equal_family_difference": mean(x/k for x, k in groups),
            "interval": [boot[24], boot[974]], "families": len(groups),
            "min_leave_one_family_out": min(((total-x)/(n-k) for x, k in groups if k < n), default=0)}


def _probabilities(rows, predictions, view, method):
    pairs = [(predictions[r["code"]][view][method], int(r[method]["status"] == "checked"))
             for r in rows]
    buckets = defaultdict(list)
    for p, hit in pairs:
        buckets[min(int(5*p), 4)].append((p, hit))
    return {"brier": mean((p-h)**2 for p, h in pairs),
            "bins": [{"lower": i/5, "n": len(b), "mean_score": mean(p for p, _ in b),
                      "observed": mean(h for _, h in b)} for i, b in sorted(buckets.items())]}


def evaluate(rows, predictions, budget, baseline):
    fixed = {k: [simulate(r, budget, m, share=s) for r in rows] for k, (m, s) in FIXED.items()}
    outcomes = dict(fixed)
    random = Random(5721)
    outcomes["random"] = [simulate(r, budget, random.choice(METHODS)) for r in rows]
    outcomes["flush"] = [simulate(r, budget, "C" if r["signals"]["D"]["two_ones"] else "P",
                                  r["costs"]["D"]) for r in rows]
    outcomes["growth"] = [simulate(r, budget, "P" if r["signals"]["O"]["growth"] else "C",
                                   r["costs"]["O"]) for r in rows]
    for key in ("R", "K", *VIEWS):
        results = []
        for row in rows:
            p = predictions[row["code"]][key]
            results.append(simulate(row, budget, p["first"], p["seconds"]))
        outcomes[key] = results

    def best(keys):
        return max(keys, key=lambda k: _quality(outcomes[k]))

    # No reserved outcome selects the baseline.
    if baseline is None:
        baseline = best(BASELINES)
    policies = {}
    for key, results in outcomes.items():
        won, negative_time = _quality(results)
        policies[key] = {"proved": won, "seconds": -negative_time,
                         "first_hits": sum(first for _, _, first in results),
                         "seconds_per_proof": -negative_time/won if won else None}
    counts = overlap(rows)
    headroom = (counts["union"] - policies[best(fixed)]["proved"])/len(rows)
    comparison = _paired(rows, outcomes["GBO"], outcomes[baseline])
    comparison.update(baseline=baseline, reference="CPU replay with amortized batch prediction time",
                      ablations={v: (policies["GBO"]["proved"] - policies[v]["proved"])/len(rows)
                                 for v in ("GB", "GO", "BO")})
    return {"policies": policies, "comparison": comparison,
            "diagnostic": {"gain_over_best_fixed": headroom,
                           "ten_per_side": min(counts["families"][k] for k in ("C_only", "P_only")) >= 10,
                           "five_point_room": headroom >= .05},
            "calibration": {v: {m: _probabilities(rows, predictions, v, m) for m in METHODS}
                            for v in VIEWS}}
