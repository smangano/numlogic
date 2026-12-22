"""Publish replayable M13 records. A signature is a diagnostic, never a filter."""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import json
from pathlib import Path

import discovery as run
from discovery_restore import restore
from oel import driver
from oel.generate import identity
from oel.record import ROOT
from oel.scanner import orbit, table
from oel.shapes import translate


def require(test, reason):
    if not test:
        raise ValueError(reason)


def old_window_range(code, args):
    """Sufficient scope of SmallMachineWeightAudit.excluded and MethodAudit.any_delay."""
    return (len(args["weights"]) <= 16 and args["gap"] + args["extra"] <= 6
            and (args["delay"] <= 3 or code in (1494, 14031, 11286, 23643, 28724)))


def evidence(rows, attempt):
    """Pick an actual replayed trace. The witness is against one premise only."""
    if attempt["verdict"] != "refuted":
        return
    if "result" in attempt:
        result = attempt["result"]
        return result["trace"], result["detail"]
    args, obj = attempt["args"], attempt["evidence"]
    seed = obj["seed"] if attempt["kind"] == "width" else obj["body"]
    path = orbit(rows, seed, args["delay"] + args["gap"])
    return list(map(str, path)), f'{attempt["kind"]} failed at delay {args["delay"]}, gap {args["gap"]}.'


def metrics(task, method, request, items, exported, *, outside=None):
    rows = table(request["data"])
    imports = {f["version"] for f in request["library"]}
    sigs, scores, trees, claims, unmatched = set(), set(), set(), set(), set()
    kinds, unsupported, edits = Counter(), Counter(), Counter()
    history = {}
    weighted = beyond = uses = 0
    witness = None
    outcomes = Counter(a["verdict"] for a in items)
    for a in items:
        if witness is None:
            witness = evidence(rows, a)
        if method == "Fixed":
            claims.add(identity([a["kind"], a["args"]]))
            kinds[a["kind"]] += 1
            if a["kind"] == "weighted":
                weighted += 1
            if a["verdict"] == "unsupported":
                unsupported[a["kind"]] += 1
            continue
        edits[a["edit"]] += 1
        trees.add(a["version"])
        uses += int(any(dep in imports for dep in a["dependencies"]))
        if "kind" not in a:
            continue
        sig = tuple(a["signature"])
        sigs.add((a["tree"][-1][0], sig))
        scores.add(sig)
        if a["kind"] == "unsupported":
            if a["verdict"] == "unsupported":
                tree = a["tree"]
                kind = ("helper" if tree[0] == "let" else "predicate" if tree[-1][0] == "forall"
                        else "zero interval" if tree[-1][3][1] == 0 else "other untranslated")
                unsupported[kind] += 1
            continue
        if a["version"] not in history:
            claim = translate(a["tree"], rows)
            require(claim and claim["method"] == a["kind"], "bad translation")
            history[a["version"]] = identity(claim), claim["args"]
        key, args = history[a["version"]]
        claims.add(key)
        kinds[a["kind"]] += 1
        if a["verdict"] == "unsupported":
            unsupported["producer"] += 1
        if a["kind"] == "weighted":
            weighted += 1
            if not old_window_range(int(task["machine"]), args):
                beyond += 1
                unmatched.add(key)
                if outside is not None:
                    trace = a.get("result", {}).get("trace", [])
                    seed = a.get("failed_seed", int(trace[0]) if trace else None)
                    example = outside.setdefault(key, dict(args=args, count=0, seed=seed,
                                                           first=a["verdict"], edit=a["edit"]))
                    example["count"] += 1

    if outcomes["verified"]:
        detail = "Checked all-input proof. Pause for independent review."
        witness = [], detail
    elif witness is None:
        witness = [], "No independently refuted premise with a trace in this slot."
    return dict(**task, method=method, attempted=len(items), completed=len(items)-outcomes["timeout"],
                screened=sum(a.get("probe_audit") is False for a in items),
                audited=sum(a.get("probe_audit") is True for a in items),
                unsupported=outcomes["unsupported"], refuted=outcomes["refuted"],
                distinct_trees=len(trees), signatures=len(sigs), score_prefixes=len(scores),
                claims=len(claims), library_in=len(imports), library_out=len(exported),
                imported_uses=uses, witness=witness[0], detail=witness[1],
                checker=items[-1]["checker"] if outcomes["verified"] else "none",
                outcomes=dict(outcomes), claim_kinds=dict(kinds), edits=dict(edits),
                unsupported_by_reason=dict(unsupported), weighted=weighted,
                beyond_window_range=beyond, distinct_beyond=len(unmatched))


def untimed(attempts):
    return [{k: v for k, v in a.items() if not k.endswith("_ms")} for a in attempts]


def compress(out, audit, task, method):
    key = run.name(task, method)
    checked = json.loads((audit / (key + ".json")).read_text())
    require(checked["sha256"] == run.digest(out / (key + ".json.gz")), "unaudited archive")
    raw = run.load_raw(out, key)
    r = raw["result"]
    items = untimed(r["attempts"])
    outside = {}
    stats = metrics(task, method, raw["request"], items, r.get("library", []), outside=outside)
    require(all(stats[k] == checked[k] for k in ("screened", "audited")) and stats["attempted"] == checked["attempts"], "replay mismatch")
    stats.update(verdict=r["verdict"], late=checked["late"], cpu_ms=r["cpu_ms"],
                 overrun_ms=r["overrun_ms"],
                 phases={k: sum(a[k] for a in r["attempts"]) for k in run.calibrate.PHASES})
    return dict(slot=stats, outside=outside, tail=items[-1] if items else None,
                history_sha256=identity(items), audit=checked)


def reconstruct(plan, task, method, carry, entry, record):
    req = run.request_for(plan, task, method, carry)
    items = restore(req, entry["attempted"], record["tail"], exported=entry["library"])
    require(identity(items) == record["history_sha256"], "history digest mismatch")
    outside = {}
    stats = metrics(task, method, req, items, entry["library"], outside=outside)
    require(outside == record["outside"], "weighted examples differ")
    require(all(record["slot"][k] == v for k, v in stats.items()), "summary mismatch")
    return len(items)


def records(plan, state):
    """Bind tasks to new requests in the frozen order, never by display label."""
    carry = {}
    entries = state["slots"]
    for task in plan["schedule"]:
        for method in plan["methods"]:
            key = run.name(task, method)
            if key not in entries:
                continue
            entry = entries[key]
            yield task, method, carry.copy(), key, entry
            if method in run.CARRY:
                carry[method] = entry["library"]


def snapshot(plan, state, archive):
    methods = plan["methods"]
    planned = len(methods)*len(plan["schedule"])
    require(state["identity"]["plan"] == run.FROZEN, "changed plan")
    require(set(state["slots"]) == set(archive), "missing history")
    slots = []
    for task, method, carry, key, entry in records(plan, state):
        item = archive[key]
        slot, audit = item["slot"], item["audit"]
        outside = item["outside"]
        require(len(outside) == slot["distinct_beyond"] and
                sum(x["count"] for x in outside.values()) == slot["beyond_window_range"],
                "incorrect coverage count")
        for digest, example in outside.items():
            rows = run.calibrate.scan.transitions(int(task["machine"]))
            claim = dict(format=driver.CLAIM, method="weighted", args=example["args"], rows=rows)
            require(identity(claim) == digest and not old_window_range(int(task["machine"]), example["args"]),
                    "bad coverage example")
            if example["seed"] is not None:
                packet = dict(format=driver.PACKET, kind="witness", body=example["seed"], candidate=claim)
                require(driver.check(claim, packet)["verdict"] == "refuted", "wrong coverage witness")
        require(all(slot[k] == v for k, v in task.items()) and slot["method"] == method,
                "mislabeled result")
        require(slot["library_in"] == len(carry.get(method, [])) and
                slot["library_out"] == len(entry["library"]), "helper mismatch")
        require(entry["sha256"] == audit["sha256"] and
                slot["attempted"] == entry["attempted"] == audit["attempts"] and
                slot["cpu_ms"] == entry["cpu_ms"] and slot["verdict"] == entry["verdict"]
                and slot["late"] == audit["late"] and
                all(slot[k] == audit[k] for k in ("screened", "audited")),
                "unaudited or inconsistent result")
        require(slot["completed"] == slot["attempted"]-slot["outcomes"].get("timeout", 0)
                and sum(slot["outcomes"].values()) == slot["attempted"]
                and sum(slot["unsupported_by_reason"].values()) == slot["unsupported"]
                and sum(slot["phases"].values()) <= slot["cpu_ms"] + 1e-6, "accounting mismatch")
        won = slot["verdict"] == "verified"
        require(int(won) == audit["in_time"] == slot["outcomes"].get("verified", 0)
                and (not won or slot["cpu_ms"] < 1000*plan["seconds"] and entry["review"])
                and (slot["verdict"] == "timeout") == (slot["cpu_ms"] >= 1000*plan["seconds"])
                and slot["verdict"] in ({"timeout", "verified", "exhausted"} if method == "Fixed"
                                       else {"timeout", "verified"}), "invalid credit")
        slots.append(slot)
    require(len(slots) == len(archive), "unknown slot")
    if any(x["review"] for x in state["slots"].values()):
        decision, reason = "review", "A candidate proof requires independent review. Late results earn no credit."
    elif len(slots) == planned and state["status"] == "complete":
        decision, reason = "stop", "No checked proof in 95 slots. Stop this configuration. All 19 questions remain open here."
    else:
        decision, reason = "incomplete", "Missing slots or unfinished verification. No comparison score."
    return dict(format="oel.discovery.v1", decision=decision, reason=reason, methods=methods,
                planned=planned, seconds=plan["seconds"], slots=slots)


def publish(source, audit, dest, jobs):
    plan = run.manifest()
    state = json.loads((source / "checkpoint.json").read_text())
    require(state["status"] in ("review", "complete"), "open run")
    totals = json.loads((audit / "total.json").read_text())
    require(totals["slots"] == len(state["slots"]), "pending audits")
    run.validate_checkpoint(source, plan, state)
    with ProcessPoolExecutor(max_workers=jobs) as pool:
        pending = {key: pool.submit(compress, source, audit, task, method)
                   for task, method, _, key, _ in records(plan, state)}
        archive = {key: f.result() for key, f in pending.items()}
    public = snapshot(plan, state, archive)
    directory = dest / "m13"
    directory.mkdir(parents=True, exist_ok=False)
    run.save(directory / "checkpoint.json", state)
    run.save(directory / "audit.json", totals)
    for key, item in archive.items():
        run.save(directory / (key + ".json"), item)
    run.save(dest / "discovery.json", public)
    print(public["reason"])


def check(dest, jobs=1, replay=None):
    plan = run.manifest()
    directory = dest / "m13"
    state = json.loads((directory / "checkpoint.json").read_text())
    archive = {key: json.loads((directory / (key + ".json")).read_text()) for key in state["slots"]}
    expected = snapshot(plan, state, archive)
    require(expected == json.loads((dest / "discovery.json").read_text()), "snapshot drift")
    print(expected["reason"])
    if replay:
        require(replay == "all" or replay in archive, "unknown replay key")
        with ProcessPoolExecutor(max_workers=jobs) as pool:
            pending = {key: pool.submit(reconstruct, plan, task, method, carry, entry, archive[key])
                       for task, method, carry, key, entry in records(plan, state)
                       if replay == "all" or replay == key}
            for key, f in pending.items():
                print(key, f.result(), "attempts reproduced", flush=True)
    return expected


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--examples", type=Path, default=ROOT / "examples")
    parser.add_argument("--publish", type=Path, nargs=2, metavar=("LOGS", "AUDIT"))
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--replay", help="all or a single key such as 01-Fixed")
    args = parser.parse_args()
    if args.publish:
        publish(*args.publish, args.examples, args.jobs)
    check(args.examples, args.jobs, args.replay)
