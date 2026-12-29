"""D1 post-stop check. One pass over the unattempted tail of the frozen queue.

Run from the diagnostic directory, with the local release files present.
    python3 -B complete.py ORIGINAL_SCREEN_DIRECTORY
    python3 -B complete.py ORIGINAL_SCREEN_DIRECTORY --verify
The verification mode never calls the search producer.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
from random import Random
import time

import diagnostic as d
from custodian import predictions, statement
from query import query
import probes
import proof

LOCAL = d.HERE / "release"
VERDICTS = {"universal", "refuted", "translation_failed", "exhausted", "failed_replay"}


def require(ok, error):
    if not ok:
        raise ValueError(error)


def read(path):
    return json.loads(path.read_bytes())


def verify_sources(archive):
    checkpoint = read(d.HERE / "checkpoint.json")
    require(d.digest(d.HERE/"manifest.json") == checkpoint["manifest"], "manifest")
    manifest = read(d.HERE / "manifest.json")
    for name, digest in manifest["files"].items():
        require(d.digest(d.HERE/name) == digest, name)
    for name, seal in manifest["seals"].items():
        path = LOCAL / (name + ".json")
        require(d.digest(path) == seal["sha256"], name)
        if name != "reference":
            predictions(path, seal)
        else:
            require(len(read(path)["references"]) == seal["count"], "reference count")
    for phase in checkpoint["phases"]:
        path = (LOCAL if phase["phase"] == "check" else archive) / (phase["phase"] + ".jsonl.gz")
        require(d.digest(path) == phase["sha256"], path.name)
    for filename, field in [("summary.json", "summary"), ("blind-key.json", "key")]:
        require(d.digest(LOCAL/filename) == checkpoint[field], field)
    require(checkpoint["valid"] and checkpoint["unclassified"] == 0, "incomplete preflight")
    return checkpoint


def recover(archive):
    """Reconcile queue against the challenge order, then recover only the bound inputs."""
    original = list(d.lines(LOCAL/"check.jsonl.gz"))
    scopes = [(i, s) for i, event, s, *rest in original if event == "scope"]
    expected = [i for i, _, screen in d.lines(archive/"challenge.jsonl.gz")
                if d.disposition(screen) == "passed"]
    Random(d.SEEDS["proof"]).shuffle(expected)
    require(expected == [i for i, _ in scopes], "changed scope order")
    require(all(x in ("unsupported", "available") for _, x in scopes), "coverage gaps")
    ids = [i for i, x in scopes if x == "available"]
    done = [i for i, event, *_ in original if event in VERDICTS]
    require(done == ids[:len(done)] and len(done) == 2, "changed proof order")
    require(original[-1] == [done[-1], "pause", "await_private_check"], "checkpoint boundary")
    wanted = set(ids)
    found = {}
    for i, cost, claim in d.lines(archive/"fit.jsonl.gz"):
        if i in wanted and type(cost) is int:
            require(i not in found and proof.applicable(claim), "invalid binding")
            found[i] = (cost, claim)
    require(len(found) == len(wanted) == len(ids), "missing or duplicate ids")
    target = found[done[-1]][1]
    require(query(statement(target)) == read(LOCAL/"query.json")["sha256"], "query mismatch")
    for author in ("codex", "claude"):
        seal = read(d.HERE/"seals.json")[author]
        require(statement(target) not in predictions(LOCAL/(author+".json"), seal), "not a miss")
    return [[i, *found[i]] for i in ids], len(done)


def finish(queue, tables, ledger, deadline):
    """Same search, resource ceiling and outside substitutions. No new shuffle."""
    pool = probes.Pool(tables, d.SEEDS["probes"])
    for i, _, claim in queue:
        if d.cpu() >= deadline:
            return "deadline"
        verdict, evidence = d.search(claim, tables)
        ledger.write(i, verdict, evidence)
        if verdict not in VERDICTS or verdict == "failed_replay":
            return "broken_replay"
        if verdict == "universal":
            for other in d.alternatives(tables, claim):
                if d.cpu() >= deadline:
                    ledger.write(i, "contrast_incomplete")
                    return "deadline"
                screen = pool.screen(other, "contrast")
                ledger.write(i, "contrast", other, screen)
                if d.disposition(screen) in ("near", "four", "partial_failure"):
                    break
            else:
                ledger.write(i, "no_contrast")
    return "finished"


def replay(queue, tables, source, paused):
    """Check every recorded invariant, counterexample, and outside comparison in order."""
    stream = iter(source)
    counts = Counter()
    pool = probes.Pool(tables, d.SEEDS["probes"])
    contrasted = set()
    verified = set()
    for i, _, claim in queue:
        n, event, evidence = next(stream)
        require(n == i and event in VERDICTS, "unexpected check")
        counts[event] += 1
        if event == "refuted":
            require(evidence["kind"] == "counterexample" and
                    probes.violates(tables, claim, evidence["x"], evidence["y"]), "false witness")
        elif event == "universal":
            require(evidence["kind"] == "proof" and
                    proof.verify(claim, tables, evidence["certificate"]), "invalid invariant")
            verified.add(i)
            for other in d.alternatives(tables, claim):
                screen = pool.screen(other, "contrast")
                require(next(stream) == [i, "contrast", list(other), screen], "contrast mismatch")
                if screen["failures"]:
                    require(screen["replayed"], "unreplayed contrast")
                    contrasted.add(i)
                    break
            else:
                require(next(stream) == [i, "no_contrast"], "unaccounted contrast")
        elif event not in ("translation_failed", "exhausted"):
            raise ValueError(event)
    if paused:
        require(next(stream) == [queue[-1][0], "pause", "await_private_check"], "pause")
    require(next(stream, None) is None, "extra events")
    counts.update(attempts=len(queue), contrasted=len(contrasted))
    return counts, verified, contrasted


def score(queue, cut, tables):
    original = (row for row in d.lines(LOCAL/"check.jsonl.gz") if row[1] != "scope")
    a, v1, c1 = replay(queue[:cut], tables, original, True)
    b, v2, c2 = replay(queue[cut:], tables, d.lines(LOCAL/"continuation.jsonl.gz"), False)
    outcomes = [[i, cost, claim, i in v1 or i in v2, i in c1 or i in c2] for i, cost, claim in queue]
    return dict(original=a, followup=b, combined=a+b), outcomes


def main(archive, verify):
    wall = time.monotonic()
    c = verify_sources(archive)
    # Receipt includes closing time. Also charge the original query and
    # conservatively allow two seconds for the manual lookup of its ID.
    prior = c["cpu"] - sum(p["seconds"] for p in c["phases"][:2]) + c["membership_cpu"] + 2
    budget = d.BUDGET[2]
    queue, cut = recover(archive)
    tables = read(d.HERE/"tables.json")
    log = LOCAL / "continuation.jsonl.gz"
    if verify:
        report = read(LOCAL/"completion.json")
        require(report["sha256"] == d.digest(log), "completion digest")
        counts, outcomes = score(queue, cut, tables)
        require(counts == report["counts"] and outcomes == read(LOCAL/"outcomes.json"), "score")
        print("Replayed", counts)
        return
    ledger = d.Journal(log)
    status = finish(queue[cut:], tables, ledger, budget-prior-d.RESERVE)
    sha = ledger.close()
    require(status == "finished", status)
    counts, outcomes = score(queue, cut, tables)
    d.dump(LOCAL / "outcomes.json", outcomes)
    report = dict(original_summary=c["summary"], status=status, counts=counts,
                  sha256=sha, outcomes_sha256=d.digest(LOCAL/"outcomes.json"),
                  prior_charged=prior, completion_cpu=d.cpu(), total_check_cpu=d.cpu()+prior,
                  check_cap=budget, completion_wall=time.monotonic()-wall)
    d.dump(LOCAL / "completion.json", report)
    require(d.cpu()+prior < budget, "budget overrun")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("archive", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    main(args.archive, args.verify)
