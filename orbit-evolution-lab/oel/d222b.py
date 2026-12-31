"""Offline D2.22b replay. A timed miss is never a mathematical exclusion."""
from hashlib import sha256
from itertools import islice
import json

from . import d222brun as run, d222bsplit as sp, d222lean, d222tasks, priced, scanner

HERE = d222tasks.D2 / "d222b"
PIN = "3bf679a7f50f0b4b50351671c8d059d77c89a8729be3993f53b375e4a50ba62d"


def example_check(table, example):
    if example is None:
        return
    old, new, proj = (example[k] for k in ("before", "after", "projection"))
    n = len(old)//2
    if (len(new) != 2*n+2 or len(proj) != n+1 or proj[0] != 0 or set(proj) != set(range(n))
            or any(list(sp.canonical(t)[0]) != t for t in (old, new))
            or any(proj[q] != old[2*proj[i//2]+i%2] for i, q in enumerate(new))):
        raise ValueError("invalid split projection")
    gap, weights = example["gap"], example["weights"]
    if gap not in (1, 2) or not weights or any(type(x) is not int or x not in range(64)
                                              or type(w) is not int or w <= 0 for x, w in weights):
        raise ValueError("invalid split witness")
    pairs = {x: scanner.orbit(table, x, gap)[-1] for x, _ in weights}
    total = sp.weighted(old, pairs, weights)
    if total[0] <= 0 or min(total) < 0:
        raise ValueError("failed split witness")


def _check_run(table, result, budget):
    price, status, levels = (result[k] for k in ("price", "status", "levels"))
    if (status not in ("proved", "exhausted", "timeout") or (price is not None) != (status == "proved")
            or (status == "timeout" and result["elapsed"] < budget)
            or (status != "timeout" and result["elapsed"] > budget)):
        raise ValueError("inconsistent stopping record")
    if (result["attempts"] != sum(row["attempts"] for row in levels)
            or result["largest"] != (levels[-1]["states"] if levels else 0)
            or result["largest"] > sp.CAP):
        raise ValueError("inconsistent reader counts")
    for i, row in enumerate(levels):
        last = i == len(levels)-1
        passed = int(last and price is not None)
        # A timeout may interrupt a reader after exactly one comparison.
        completed = 2*row["attempts"] - int(passed and price["gap"] == 1)
        total = sum(row[k] for k in ("single", "joint", "infeasible", "unresolved", "passed"))
        if (row["passed"] != passed or total-completed not in range(1+int(last and status == "timeout"))
                or any(type(v) is not int or v < 0 for v in row.values())):
            raise ValueError("inconsistent stride counts")
    if price is not None:
        priced.validate(price, max_states=sp.CAP)
        if len(price["end"]) != result["largest"]:
            raise ValueError("wrong winning size")
        shape = tuple(price["next"])
        if sp.canonical(shape)[0] != shape:
            raise ValueError("expected canonical reader")
        body = priced.produce(table, price, max_states=sp.CAP)
        priced.check(table, price, body, max_states=sp.CAP)


def check():
    raw = (HERE / "report.json").read_bytes()
    if sha256(raw).hexdigest() != PIN:
        raise ValueError("D2.22b report changed")
    report = json.loads(raw)
    tasks = sp.tasks()
    if report["seconds"] != run.SECONDS or len(tasks) != len(report["cases"]):
        raise ValueError("wrong D2.22b comparison")
    for case, task in zip(report["cases"], tasks):
        if any(case[k] != task[k] for k in ("code", "rows", "family")):
            raise ValueError("task drift")
        table = scanner.table(case["rows"])
        example_check(table, case["example"])
        runs = case["runs"]
        extra = run.METHODS[1:] if run.exclusive(runs) else ()
        for group, methods, budget in ((runs, run.METHODS, run.SECONDS),
                                       (case["extensions"], extra, run.SECONDS*10)):
            if tuple(row["method"] for row in group) != methods:
                raise ValueError("missing comparison arm")
            for result in group:
                _check_run(table, result, budget)
    return report


def certificates(report):
    for case in report["cases"]:
        code = case["code"]
        for tag, group in (("Equal", case["runs"]), ("Extended", case["extensions"])):
            for result in group:
                if result["price"]:
                    name = f"D222.Splits.C{code}.{tag}.{result['method']}"
                    yield name, d222lean._price(code, result["price"])


def replay(report):
    certs = list(certificates(report))
    source = d222lean._source(certs)
    if (HERE / "D222b.lean").read_text() != source:
        raise ValueError("D2.22b certificates do not match the saved readers")
    if certs:
        d222lean._compile(source, [name for name, _ in certs], "import D222Exclusion\n", [])
    return len(certs)


def _audit_splits(table, result):
    """Reconstruct selected memories and rejection witnesses, without solver calls.

    The selection policy consumes only the finite witnesses. Missed solver
    deadlines and global infeasibility both supply the same empty guidance.
    """
    root = sp.canonical(tuple(q for q, _ in table))[0]
    samples = {g: {x: scanner.orbit(table, x, g)[-1] for x in range(64)} for g in (1, 2)}
    example = []
    levels = run._levels(result["method"], root, samples, example, float("inf"))
    tested = None
    for row in result["levels"]:
        level = levels.send(tested)
        tested = []
        strides = sum(row[k] for k in ("single", "joint", "infeasible", "unresolved", "passed"))
        counts = [0, 0]
        for shape in level:
            if not strides:
                break
            obs = {}
            for gap, pairs in samples.items():
                if not strides:
                    break
                weights = sp.witness(shape, list(pairs.items()))
                if weights:
                    obs[gap] = weights
                    counts[int(len(weights) > 1)] += 1
                strides -= 1
            tested.append((shape, obs))
        if (strides or counts != [row["single"], row["joint"]]
                or len(level[0]) != 2*row["states"]):
            raise ValueError("split selection or sample rejections changed")
        if row["passed"] and list(tested[-1][0]) != result["price"]["next"]:
            raise ValueError("incorrect winning split")
    return example[1] if example else None


def audit(report):
    """Check method attribution. No searches beyond the saved prefixes."""
    for case in report["cases"]:
        table = scanner.table(case["rows"])
        for r in case["runs"] + case["extensions"]:
            if r["method"] in ("guided", "random"):
                example = _audit_splits(table, r)
                if r["method"] == "guided" and case["example"] != example:
                    raise ValueError("incorrect illustration")
            elif r["method"] == "ordered" and r["price"]:
                i = r["levels"][-1]["attempts"]-1
                shape = next(islice(run.rank_search.shapes(r["largest"]), i, None))
                if list(shape) != r["price"]["next"]:
                    raise ValueError("wrong enumeration rank")
            elif r["method"] == "suffix":
                root = sp.canonical(tuple(q for q, _ in table))[0]
                for k, level in enumerate(r["levels"], 1):
                    if len(sp.suffix(root, k)) != 2*level["states"]:
                        raise ValueError("wrong suffix product")
                if r["status"] == "exhausted" and len(sp.suffix(root, r["attempts"]+1)) <= 2*sp.CAP:
                    raise ValueError("early suffix cutoff")


def matched(report):
    """Descriptive comparison through the last size both arms fully visited."""
    misses = [c for c in report["cases"] if not any(r["price"] for r in c["runs"])]
    limit = min(r["largest"] for c in misses for r in c["runs"][:2])-1
    totals = []
    for c in misses:
        pair = [[l for l in r["levels"] if l["states"] <= limit] for r in c["runs"][:2]]
        if len({tuple((l["states"], l["attempts"]) for l in arm) for arm in pair}) != 1:
            raise ValueError("different sample sizes")
        totals.append(pair)
    return limit, [{k: sum(l[k] for pair in totals for l in pair[i])
                    for k in ("attempts", "infeasible", "unresolved")} for i in (0, 1)]


def summary(report):
    cases = report["cases"]
    for i, method in enumerate(run.METHODS):
        hits = [c for c in cases if c["runs"][i]["price"]]
        families = len({c["family"] for c in hits})
        readers = ", ".join(f"{c['code']} ({c['runs'][i]['largest']} states)" for c in hits)
        yield (f"{method} {len(hits)}/{len(cases)} tables in {families} "
               f"{'family' if families == 1 else 'families'}. {readers}").rstrip()
    for case in cases:
        for r in case["extensions"]:
            yield f"10x control {case['code']} {r['method']} {r['status']}"
    leads = [c["code"] for c in cases if c["code"] != 315 and c["extensions"]
             and not any(r["price"] for r in c["extensions"])]
    yield f"Non-calibration guided wins surviving all controls at 10x time {leads or 'none'}."
    limit, comparison = matched(report)
    for method, stats in zip(run.METHODS, comparison):
        escaped = stats["infeasible"]+stats["unresolved"]
        yield (f"On common misses through {limit} states, {method} cleared the sample on "
               f"{escaped}/{2*stats['attempts']} comparisons, {stats['unresolved']} unresolved.")
