"""D2.5 supervised selection from a frozen D2.4 proof history."""
from itertools import product

from . import d2journal, d24, d24check, d24search, d25labels, d25model

FORMAT = "oel.d25.learning.v1"
METHODS = ["random", "guided", "cheap", "winners", "retained", "shuffled"]
GROUPS = [["Plain"], ["Doubling"], ["Ratio"], ["Phase", "Two phases"], ["Mirror"]]
SOURCE = "3401761dac05f170a152d9c054c199cb7390475d26f421f270a35c75b4f465fc"
AUDIT = "93b2c4ff1896495553008b9dd241d8b6dd6c574b67ad708afa7123ee507dfc3e"


def validate(plan, source, audit):
    """Fix corpus and splits independently of the submitted report."""
    if (type(plan) is not dict or set(plan) != {
            "format", "methods", "seeds", "budget", "groups", "source", "audit"}
            or plan["format"] != "oel.d25.plan.v1"
            or plan["groups"] != GROUPS or plan["methods"] != METHODS
            or type(plan["seeds"]) is not list or not 1 <= len(plan["seeds"]) <= 8
            or any(type(s) is not int or not 4 <= s < 2**32 for s in plan["seeds"])
            or len(set(plan["seeds"])) != len(plan["seeds"])
            or type(plan["budget"]) is not int or not 1 <= plan["budget"] <= 80):
        raise ValueError("expected a D2.5 plan with fixed groups and fresh seeds")
    if (plan["source"] != SOURCE or plan["audit"] != AUDIT
            or d2journal.digest(source) != SOURCE or d2journal.digest(audit) != AUDIT):
        raise ValueError("D2.4 history or deletion audit differs from the pinned inputs")


def train(plan, source, audit, *, replay=True):
    validate(plan, source, audit)
    d24.verify(source["plan"], source, replay=replay)
    tasks = [t for group in plan["groups"] for t in group]
    models = []
    for held in plan["groups"]:
        examples = d25labels.examples(source, audit, held)
        models.append(d25model.fit(examples, held, [t for t in tasks if t not in held]))
    return models


def _summary(runs):
    stats, won = {}, {}
    for method in METHODS:
        selected = [r for r in runs if r["method"] == method]
        wins = [r for r in selected if r["first"] is not None]
        won[method] = {(r["task"], r["seed"]) for r in wins}
        votes = [v for r in selected for v in r["votes"]]
        stats[method] = dict(
            wins=len(wins), runs=len(selected), direct=sum(r["first"] == 1 for r in wins),
            tasks=sorted({r["task"] for r in wins}),
            proposals=sum(len(r["log"]) for r in selected),
            votes=len(votes), overrides=sum(v[3] != v[4] for v in votes))
    for method in METHODS:
        stats[method]["retained_only"] = sorted(map(list, won["retained"] - won[method]))
        stats[method]["comparison_only"] = sorted(map(list, won[method] - won["retained"]))
    return stats


def _trial(task, model, method, seed, budget, oracle):
    votes = []
    tournament = d25model.tournament(method, model, votes)
    engine = "random" if method == "random" else "guided"
    trial = d24search.search(task, engine, seed, budget, oracle, tournament=tournament)
    return dict(trial, method=method, votes=votes)


def _build(plan, source, audit, *, saved=None, replay=True, progress=None):
    models = train(plan, source, audit, replay=replay)
    held = {name: model for model in models for name in model["held"]}
    tasks = [t for t in source["plan"]["tasks"] if t["name"] in held]
    if saved is not None and len(saved) != len(tasks)*len(plan["seeds"])*len(METHODS):
        raise ValueError("incomplete D2.5 ledger")
    trials, proofs = [], {}
    for task, seed, method in product(tasks, plan["seeds"], METHODS):
        oracle = d24check.solver_step
        if saved is not None:
            # Only solver answers are read. Recompute every other field, including
            # both tournament draws, the learned vote and the choice actually made.
            oracle = d24._recorded(saved[len(trials)])
        r = _trial(task, held[task["name"]], method, seed, plan["budget"], oracle)
        if r["winner"] is not None:
            request = (task, {"candidate": r["winner"]})
            proofs.setdefault(d2journal.encode(request), request)
        trials.append(r)
        if progress:
            progress(r)
    if replay:
        d24._batch(list(proofs.values()))
    # The all-task credit list is for inspection only. No model reads this view.
    return dict(format=FORMAT, plan_id=d2journal.digest(plan), plan=plan,
                features=d25model.FEATURES[:], models=models,
                credits=d25labels.credits(source, audit, []), summary=_summary(trials),
                distinct=dict(proofs=len(proofs)), runs=trials)


def run(plan, source, audit, progress=None):
    return _build(plan, source, audit, progress=progress)


def verify(plan, source, audit, report, *, replay=False):
    """Integrity alone trusts recorded solver successes. Replay also proves them."""
    if (type(report) is not dict or report.get("format") != FORMAT
            or type(report.get("runs")) is not list or any(
                type(r) is not dict or type(r.get("log")) is not list
                or any(type(row) is not dict for row in r["log"]) for r in report["runs"])):
        raise ValueError("expected a D2.5 ledger")
    expected = _build(plan, source, audit, saved=report["runs"], replay=replay)
    if d2journal.encode(report) != d2journal.encode(expected):
        raise ValueError("report differs from reconstructed D2.5 training or search")
    return dict(mode="Lean" if replay else "integrity", plan_id=expected["plan_id"],
                runs=len(expected["runs"]), proofs=expected["distinct"]["proofs"] if replay else 0,
                wins={m: s["wins"] for m, s in expected["summary"].items()})
