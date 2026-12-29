"""Reconcile the local D1 references, screens, proof outcomes and blind draw.

    python3 -B references.py RESTORED_DIR > /tmp/reference-audit.json

Only the fitting and challenge files come from RESTORED_DIR. The two proof
logs remain separate. This reader performs no screening or proof search.
"""
from collections import Counter, defaultdict
from itertools import combinations, permutations
import json
from pathlib import Path
import sys

import blind
import diagnostic as d
import proof
import syntax
from oel import scanner


RELEASE = d.HERE / "release"


def checked(path, expected):
    if d.digest(path) != expected:
        raise ValueError(f"checksum mismatch for {path.name}")
    return json.loads(path.read_bytes())


def structural(tables):
    """Evaluate only the sufficient structural hypotheses in reference.json."""
    eligible = {
        "One tick": [(i,) for i in range(len(tables))],
        "One flush": [(i,) for i, t in enumerate(tables)
                      if all(t[2*t[2*q][0]][1] == 0 for q in range(3))],
        "Pair": [(i,) for i, t in enumerate(tables) if t[0][0] == t[1][0]],
        "Renaming": [], "Even branch": [], "Odd branch": [],
    }
    for i, j in combinations(range(len(tables)), 2):
        a, b = tables[i], tables[j]
        # Equivalence under scan.family ignores the start. For a branch
        # match the two *destinations*, without matching the discarded bit.
        maps = [p for p in permutations(range(3))
                if all((p[dest], out) == tuple(b[2*p[k//2] + k%2])
                       for k, (dest, out) in enumerate(a))]
        if maps:
            eligible["Renaming"].append((i, j))
        for bit, name in enumerate(("Even branch", "Odd branch")):
            if any(p[a[bit][0]] == b[bit][0] for p in maps):
                eligible[name].append((i, j))
    return eligible


def variants(entry, n):
    """All permitted spellings, with independent price and scope checks."""
    if entry["pattern"] is None:
        if entry["least_cost"] is not None or entry["checker"]:
            raise ValueError("unexpected inexpressible reference")
        return
    scope, guard, op, left, right = entry["pattern"].split()
    prices = {t: p for t, p, _ in syntax._terms(scope)}
    cost = syntax.BASE[scope] + syntax.GUARDS[scope][guard] + 1 + prices[left] + prices[right]
    if op not in syntax.OPS or cost != entry["least_cost"]:
        raise ValueError("sealed price disagrees with grammar")
    for indices in combinations(range(n), 2 if scope == "T" else 1):
        a, b = indices if scope == "T" else (indices[0], -1)
        claim = scope, a, b, guard, op, left, right
        if proof.applicable(claim) != entry["checker"]:
            raise ValueError("sealed coverage disagrees with catalogue")
        yield claim
        if op == "=" and left != right:
            yield (*claim[:-2], right, left)


def proposals(events):
    """Read paired events. Require every non-reflexive equality in both orders."""
    pending = {}
    events = iter(events)
    for raw, (i, cost, claim) in enumerate(events, 1):
        j, event, data = next(events, (None, None, None))
        if i != j or i != raw or type(cost) is not int:
            raise ValueError("unpaired proposal")
        owner = None
        if claim[4] == "=" and claim[-1] != claim[-2]:
            key = (cost, *claim)
            owner = pending.pop(key, None)
            if owner is None:
                reverse = (*key[:-2], key[-1], key[-2])
                if reverse in pending:
                    raise ValueError("duplicate spelling")
                pending[reverse] = i
        if (event == "alias") != (owner is not None) or (owner is not None and data != owner):
            raise ValueError("invalid alias")
        yield i, cost, claim, event, data
    if pending:
        raise ValueError("missing reverse spelling on a completed level")


def read_checks(events, scopes, *, continuation=False):
    """Read verdicts without counting multiple contrast probes as proofs."""
    outcomes = {}
    for i, event, *payload in events:
        if event == "scope":
            if continuation or i in scopes or payload[0] not in ("available", "unsupported"):
                raise ValueError("invalid coverage")
            scopes[i] = payload[0]
        elif event in ("translation_failed", "exhausted", "refuted", "universal", "failed_replay"):
            if i in outcomes or scopes.get(i) != "available":
                raise ValueError("invalid dispatch")
            outcomes[i] = dict(verdict=event)
        elif event == "pause":
            continue
        elif (i not in outcomes or outcomes[i]["verdict"] != "universal"
              or "contrast" in outcomes[i]):
            raise ValueError("invalid contrast")
        elif event == "contrast":
            if d.disposition(payload[1]) in ("near", "four", "partial_failure"):
                outcomes[i]["contrast"] = "replayed"
        elif event in ("no_contrast", "contrast_incomplete"):
            outcomes[i]["contrast"] = event
        else:
            raise ValueError("unexpected proof log event")
    if any(v["verdict"] == "universal" and "contrast" not in v for v in outcomes.values()):
        raise ValueError("unfinished contrast")
    return outcomes


def reconcile(fit, challenges, scopes, targets, packet, totals, available, traces):
    """Join at the raw event before the logged exclusion, screen or dispatch."""
    for i, cost, claim, event, data in proposals(fit):
        row = totals[cost, claim[0]]
        row["raw"] += 1
        reference = targets.pop(tuple(claim), None)
        if reference and cost != reference["least_cost"]:
            raise ValueError("wrong price in ledger")
        if event == "alias":
            row["alias"] += 1
            if data in traces:
                traces[data]["alias"] = i
            continue
        row["distinct"] += 1
        extra = {}
        if event == "discard":
            status = "discard"
            row[status] += 1
            extra["reason"] = data
        elif event == "fit":
            status = d.disposition(data)
            row["fit_" + status] += 1
            if status == "passed":
                event, data = "challenge", challenges.pop(i)
                status = d.disposition(data) if data else "passed"
                row["challenge_" + status] += 1
            if status == "passed":
                status = scopes.pop(i)
                if proof.applicable(claim) != (status == "available"):
                    raise ValueError("incorrect scope classification")
                if status == "available":
                    available[i] = cost, claim[0]
                row[status] += 1
            elif i in packet or reference:
                extra.update(phase=event, failures=data["failures"], tried=data["tried"],
                             witness=data["witness"])
        else:
            raise ValueError("invalid fitting event")
        if i in packet or reference:
            traces[i] = dict(id=i, cost=cost, status=status, **extra)
            if reference:
                binding = list(claim[1:3] if claim[0] == "T" else claim[1:2])
                traces[i].update(binding=binding, eligible=binding in reference["eligible_bindings"])
                reference["instances"].append(traces[i])
        yield i, claim, status

    if challenges or scopes or targets:
        raise ValueError("unmatched challenge, coverage or expected raw spelling")


def apply_outcomes(totals, available, outcomes):
    for i, result in outcomes.items():
        row = totals[available.pop(i)]
        row["attempted"] += 1
        row[result["verdict"]] += 1
        if result.get("contrast") == "replayed":
            row["contrasted"] += 1


def matrix(references):
    """Each eligible reference votes once. Other bindings retain their traces."""
    cells = {key: dict(covered=0, unsupported=0, unknown=0) for key in ("appeared", "absent")}
    excluded = []
    for ref in references:
        instances = ref["instances"]
        hits = [x for x in instances if x["eligible"]]
        for prefix, rows in (("", instances), ("eligible_", hits)):
            ref[prefix + "raw"] = sum(1 + ("alias" in x) for x in rows)
            ref[prefix + "distinct"] = len(rows)
            for key in ("original", "final"):
                ref[prefix + key] = dict(Counter(x[key] for x in rows))
        if not ref["eligible_bindings"]:
            excluded.append(ref["name"])
            continue
        coverage = {True: "covered", False: "unsupported", None: "unknown"}[ref["checker"]]
        cells["appeared" if hits else "absent"][coverage] += 1
    return dict(**cells, no_eligible_instance=excluded)


def audit(folder):
    checkpoint = json.loads((d.HERE / "checkpoint.json").read_bytes())
    manifest = checked(d.HERE / "manifest.json", checkpoint["manifest"])
    tables = [scanner.table(t) for t in checked(d.HERE / "tables.json", manifest["files"]["tables.json"])]
    summary = checked(RELEASE / "summary.json", checkpoint["summary"])
    key = checked(RELEASE / "blind-key.json", checkpoint["key"])
    seal = manifest["seals"]["reference"]
    entries = checked(RELEASE / "reference.json", seal["sha256"])["references"]
    if len(entries) != seal["count"] or summary["through"] != syntax.CAP:
        raise ValueError("expected complete D1 ledger and reference list")
    for phase in checkpoint["phases"]:
        source = RELEASE if phase["phase"] == "check" else folder
        path = source / (phase["phase"] + ".jsonl.gz")
        if d.digest(path) != phase["sha256"]:
            raise ValueError(f"checksum mismatch for {path.name}")

    bindings = structural(tables)
    targets, refs = {}, []
    for entry in entries:
        name = entry["name"]
        eligible = [] if entry["eligible"] == "retired" else bindings[name]
        ref = dict(name=name, pattern=entry["pattern"], checker=entry["checker"],
                   least_cost=entry["least_cost"], eligible_bindings=list(map(list, eligible)),
                   cost_status="reached" if entry["pattern"] else "inexpressible",
                   instances=[])
        refs.append(ref)
        for claim in variants(entry, len(tables)):
            targets[claim] = ref

    completion = json.loads((RELEASE / "completion.json").read_bytes())
    followup = RELEASE / "continuation.jsonl.gz"
    if (completion["status"] != "finished" or completion["original_summary"] != checkpoint["summary"]
            or d.digest(followup) != completion["sha256"]):
        raise ValueError("unverified continuation")
    scopes = {}
    original = read_checks(d.lines(RELEASE / "check.jsonl.gz"), scopes)
    continuation = read_checks(d.lines(followup), scopes, continuation=True)
    queue = [i for i, status in scopes.items() if status == "available"]
    attempted = [*original, *continuation]
    if queue != attempted:
        raise ValueError("missing or out-of-order attempts")
    challenges = {}
    for i, event, screen in d.lines(folder / "challenge.jsonl.gz"):
        if event != "challenge" or i in challenges:
            raise ValueError("invalid challenge")
        challenges[i] = None if d.disposition(screen) == "passed" else screen
    available, traces = {}, {}
    totals = defaultdict(Counter)
    packet = {entry["id"] for entry in key["entries"]}
    draw = blind.sample(reconcile(d.lines(folder / "fit.jsonl.gz"), challenges, scopes,
                                  targets, packet, totals, available, traces))
    if any(draw[k] != key[k] for k in draw):
        raise ValueError("blind sample mismatch")
    if blind.render(draw["entries"], tables).encode() != (d.HERE / "REVIEW.md").read_bytes():
        raise ValueError("rendered packet mismatch")

    apply_outcomes(totals, available, original)
    before = d.summary(totals, len(tables))
    if any(before[k] != summary[k] for k in before):
        raise ValueError("original cost and coverage tables disagree")
    apply_outcomes(totals, available, continuation)
    after = d.summary(totals, len(tables))
    for i, row in traces.items():
        status = row["status"]
        initial = "not_dispatched" if status == "available" else status
        row["original"] = original.get(i, {}).get("verdict", initial)
        outcome = continuation.get(i, original.get(i, {}))
        row["final"] = outcome.get("verdict", initial)
        if "contrast" in outcome:
            row["contrast"] = outcome["contrast"]
    questions = [dict(number=k, group=e["group"], **traces[e["id"]])
                 for k, e in enumerate(draw["entries"], 1)]
    return dict(matrix=matrix(refs), references=refs, packet=questions,
                original=before["overall"], final=after)


if __name__ == "__main__":
    print(json.dumps(audit(Path(sys.argv[1])), indent=2, sort_keys=True))
