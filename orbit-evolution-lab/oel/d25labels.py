"""Structural labels from a replayed D2.4 history and its pinned deletion audit."""
from collections import defaultdict
from copy import deepcopy

from . import d2journal, d24check, d24lang


def _necessary(task, group):
    """Return the one-based positions whose single deletion has a checked failure."""
    winner = group["candidate"]
    d24lang.validate_candidate(winner)
    clauses = winner["clauses"]
    tests = group["subsets"]
    if type(tests) is not list or any(
            type(t) is not dict or set(t) != {"keep", "status", "step"} for t in tests):
        raise ValueError("invalid D2.4 deletion tests")
    by_keep = {d2journal.encode(t["keep"]): t for t in tests}
    if len(by_keep) != len(tests):
        raise ValueError("duplicate D2.4 deletion")
    needed = {}
    for i, clause in enumerate(clauses, 1):
        keep = [k for k in range(1, len(clauses)+1) if k != i]
        test = by_keep.get(d2journal.encode(keep))
        if test is None:
            raise ValueError("missing D2.4 single deletion")
        if test["status"] == "proved" and test["step"] is None:
            continue
        reduced = dict(winner, clauses=[clauses[k-1] for k in keep])
        if (test["status"] != "step" or not d24check.valid_failure(task, reduced, test["step"])
                or d24lang.holds(clauses, test["step"]["before"])):
            raise ValueError("invalid D2.4 single deletion witness")
        needed[i] = clause
    return needed


def _ancestors(run):
    """Follow both parents and pass through duplicates without labelling them."""
    log = run["log"]
    pending = list(log[-1]["parents"])
    seen = set()
    while pending:
        i = pending.pop()
        if i not in seen:
            seen.add(i)
            pending.extend(log[i-1]["parents"])
    return [log[i-1] for i in sorted(seen) if log[i-1]["status"] in ("initial", "step")]


def extract(report, audit, exclude):
    """Return unique training examples and individual credit records.

    The driver pins both inputs and replays the history. Binding the audit to
    the full report precedes filtering. All label decisions use training runs
    only. Exact clause overlap on an ancestry path does not establish causality.
    """
    if (audit.get("format") != "oel.d24.deletions.v1"
            or audit.get("report_id") != d2journal.digest(report)):
        raise ValueError("D2.4 deletion audit does not match the history")
    tasks = {t["name"]: t for t in report["plan"]["tasks"] if t["name"] not in exclude}
    groups = {}
    for group in audit["groups"]:
        name = group["task"]
        if name not in tasks:
            continue
        key = name, d2journal.encode(group["candidate"])
        if key in groups:
            raise ValueError("duplicate D2.4 winner group")
        groups[key] = group

    rows, edges, needed = {}, [], {}
    uses = defaultdict(list)
    for run in report["runs"]:
        name = run["task"]
        if name not in tasks:
            continue
        for row in run["log"]:
            candidate = row["candidate"]
            if row["status"] == "duplicate" or not candidate["clauses"]:
                continue
            key = name, d2journal.encode(candidate)
            if key not in rows:
                rows[key] = dict(task=name, candidate=deepcopy(candidate),
                                 winner=False, retained=False)
            if row["status"] == "proved":
                rows[key]["winner"] = True
        winner = run["winner"]
        if winner is None:
            continue
        key = name, d2journal.encode(winner)
        if key not in groups:
            raise ValueError("missing D2.4 winner group")
        uses[key].append([run["method"], run["seed"], run["first"]])
        if key not in needed:
            needed[key] = _necessary(tasks[name], groups[key])
        for parent in _ancestors(run):
            p = parent["candidate"]
            for position, clause in needed[key].items():
                if clause not in p["clauses"] or (clause[3] and p["aux"] != winner["aux"]):
                    continue
                rows[name, d2journal.encode(p)]["retained"] = True
                edges.append(dict(task=name, method=run["method"], seed=run["seed"],
                                  first=run["first"], ancestor=parent["i"], clause=position))
    if uses.keys() != groups.keys() or any(
            d2journal.encode(uses[k]) != d2journal.encode(g.get("uses")) for k, g in groups.items()):
        raise ValueError("D2.4 winner uses do not match the history")
    return [rows[k] for k in sorted(rows)], edges


def examples(report, audit, exclude):
    return extract(report, audit, exclude)[0]


def credits(report, audit, exclude):
    return extract(report, audit, exclude)[1]
