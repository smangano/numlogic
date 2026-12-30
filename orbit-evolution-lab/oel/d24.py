"""D2.4 pilot, frozen controls and evidence replay. The solver never awards credit."""
from collections import Counter
from itertools import combinations, product
import json

from . import d2journal, d24check, d24lang, d24lean, d24search

FORMAT = "oel.d24.evolution.v1"


def validate_plan(plan):
    if (type(plan) is not dict or set(plan) != {"format", "seeds", "tasks", "budget", "methods"}
            or plan["format"] != "oel.d24.plan.v1" or plan["methods"] != d24search.METHODS
            or type(plan["seeds"]) is not list or not 1 <= len(plan["seeds"]) <= 8
            or any(type(x) is not int or not 0 <= x < 2**32 for x in plan["seeds"])
            or len(set(plan["seeds"])) != len(plan["seeds"])
            or type(plan["tasks"]) is not list or not 1 <= len(plan["tasks"]) <= 16
            or type(plan["budget"]) is not int or not 1 <= plan["budget"] <= 256
            or len(plan["tasks"])*len(plan["seeds"])*plan["budget"] > 8000):
        raise ValueError("expected a bounded D2.4 plan")
    for t in plan["tasks"]:
        d24lang.validate_task(t)
    if len({t["name"] for t in plan["tasks"]}) != len(plan["tasks"]):
        raise ValueError("task names must be unique")


def _batch(requests):
    """Replay all distinct claims, with all evidence derived from typed data."""
    for start in range(0, len(requests), 8):
        part = requests[start:start+8]
        expected = ["refuted" if "word" in e else "proved" for _, e in part]
        if d24lean.replay(part)[1] != expected:
            raise ValueError("Lean disagrees with the submitted result")
    return len(requests)


def controls(plan, data):
    """Deliberately independent from search. Require coverage of every named task."""
    validate_plan(plan)
    if (type(data) is not list or any(type(x) is not dict for x in data)
            or [x.get("task") for x in data] != [t["name"] for t in plan["tasks"]]):
        raise ValueError("controls must match all tasks in order")
    requests = [(t, {k: v for k, v in x.items() if k != "task"})
                for t, x in zip(plan["tasks"], data)]
    return dict(mode="Lean", controls=_batch(requests))


def _summary(plan, runs):
    won = {}
    stats = {}
    for method in plan["methods"]:
        selected = [r for r in runs if r["method"] == method]
        wins = [r for r in selected if r["first"] is not None]
        won[method] = {(r["task"], r["seed"]) for r in wins}
        stats[method] = dict(runs=len(selected), wins=len(wins),
                             tasks=sorted({r["task"] for r in wins}),
                             origins=dict(Counter(r["log"][-1]["kind"] for r in wins)),
                             proposals=sum(len(r["log"]) for r in selected))
    for method in ("enumerate", "random", "evolve"):
        stats[method]["guided_only"] = sorted(map(list, won["guided"] - won[method]))
        stats[method]["control_only"] = sorted(map(list, won[method] - won["guided"]))
    return stats


def _recorded(run):
    """A solver witness may differ by version. Validate it using the actual step."""
    if type(run) is not dict or type(run.get("log")) is not list:
        raise ValueError("expected a recorded search")
    answers = iter(r for r in run["log"] if type(r) is dict and r.get("stage") == "solver")

    def oracle(task, candidate):
        r = next(answers, None)
        if r is None or d2journal.encode(r.get("candidate")) != d2journal.encode(candidate):
            raise ValueError("missing or mismatched solver record")
        # A null answer remains an untrusted recorded win until Lean replay.
        return r.get("step")
    return oracle


def _build(plan, *, saved=None, replay=True, progress=None):
    validate_plan(plan)
    tasks = plan["tasks"]
    witnesses = [dict(task=t["name"], word=d24check.counterexample(t)) for t in tasks]
    negatives = [(t, {"word": x["word"]}) for t, x in zip(tasks, witnesses) if x["word"] is not None]
    eligible = [t for t, x in zip(tasks, witnesses) if x["word"] is None]
    # Only actual input counterexamples can remove a target.
    if replay:
        _batch(negatives)
    runs, winners = [], {}
    for task, seed, method in product(eligible, plan["seeds"], plan["methods"]):
        if saved is None:
            oracle = d24check.solver_step
        else:
            if len(runs) >= len(saved):
                raise ValueError("incomplete search ledger")
            oracle = _recorded(saved[len(runs)])
        r = d24search.search(task, method, seed, plan["budget"], oracle)
        if r["winner"] is not None:
            request = (task, {"candidate": r["winner"]})
            winners.setdefault(d2journal.encode(request), request)
        runs.append(r)
        if progress:
            progress(r)
    if replay:
        _batch(list(winners.values()))
    return dict(format=FORMAT, plan_id=d2journal.digest(plan), plan=plan,
                controls=witnesses, summary=_summary(plan, runs), runs=runs,
                distinct=dict(proofs=len(winners), refutations=len(negatives)))


def run(plan, progress=None):
    return _build(plan, progress=progress)


def verify(plan, report, *, replay=False):
    """Reconstruct every attempt, score, parent selection and archive before credit."""
    if (type(report) is not dict or type(report.get("runs")) is not list
            or report.get("format") != FORMAT):
        raise ValueError("expected a D2.4 report")
    expected = _build(plan, saved=report["runs"], replay=replay)
    if d2journal.encode(report) != d2journal.encode(expected):
        raise ValueError("report differs from reconstructed D2.4 search")
    return dict(mode="Lean" if replay else "integrity", plan_id=expected["plan_id"],
                runs=len(expected["runs"]), replayed=sum(expected["distinct"].values()) if replay else 0,
                wins={m: s["wins"] for m, s in expected["summary"].items()})


def deletions(plan, report):
    """Post-run only. Keep the auxiliary update fixed and check every proper subset."""
    verify(plan, report, replay=True)
    tasks = {t["name"]: t for t in plan["tasks"]}
    groups, reduced = {}, {}
    for run in report["runs"]:
        candidate = run["winner"]
        if candidate is None:
            continue
        name = run["task"]
        key = d2journal.encode([name, candidate])
        if key not in groups:
            tests = []
            clauses = candidate["clauses"]
            for size in range(len(clauses)):
                for keep in combinations(range(len(clauses)), size):
                    part = dict(candidate, clauses=[clauses[i] for i in keep])
                    result = d24check.assess(tasks[name], part)
                    tests.append(dict(keep=[i+1 for i in keep], status=result["status"],
                                      step=result["step"]))
                    if result["status"] == "proved":
                        reduced[d2journal.encode([name, part])] = (tasks[name], {"candidate": part})
            groups[key] = dict(task=name, candidate=candidate, uses=[], subsets=tests)
        groups[key]["uses"].append([run["method"], run["seed"], run["first"]])
    return dict(format="oel.d24.deletions.v1", report_id=d2journal.digest(report),
                distinct_reductions=_batch(list(reduced.values())), groups=list(groups.values()))


def encode(report):
    """One proposal per line so that even the full lineage stays inspectable."""
    dump = lambda x: json.dumps(x, separators=(",", ":"), allow_nan=False)
    lines = ["{"] + [f'  "{k}": {dump(v)},' for k, v in report.items() if k != "runs"]
    blocks = []
    for r in report["runs"]:
        header = dump({k: v for k, v in r.items() if k != "log"})
        body = ",\n".join("      "+dump(row) for row in r["log"])
        blocks.append("    " + header[:-1] + ',"log":[\n' + body + "\n    ]}")
    lines.extend(['  "runs": [', ",\n".join(blocks), "  ]", "}", ""])
    return "\n".join(lines)
