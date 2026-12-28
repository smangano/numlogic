"""Replay proofs and check matched admissions in the two M15 ablations."""
import argparse
import ast
from collections import Counter
from dataclasses import fields
from concurrent.futures import ProcessPoolExecutor
import gzip
import hashlib
import json
from pathlib import Path
import re
from statistics import median

import audit_m15 as old
import m15
from m15_scoring import METHODS, VARIANTS, fingerprint
from oel.m15program import Plan, potential
from oel.m15proof import accepts, project

DEFAULT = m15.LAB / "examples/m15/scoring"
FEATURE = "first.True.flat"
P = re.compile(rb"^\('P', (\d+), .*?, \((?:(\d+), (\d+))?\), ([0-3])\)\n$")
T = re.compile(rb"^\('T', (\d+), ([0-6]), '([^']+)', .*, ([0-2])\)\n$")


def require(test, why):
    if not test:
        raise ValueError(why)


def variant_tape(path, r, common):
    """Audit admissions and the two different table-check schedules in one pass."""
    lazy = r["method"] == "prefix_lazy"
    trace, prefix = hashlib.sha256(), hashlib.sha256()
    scores, outcomes = Counter(), Counter()
    pending, due = set(), []
    serial = tables = feature = priced = 0
    recent, winner, changes = {}, None, []
    with gzip.open(path, "rb") as f:
        for line in f:
            trace.update(line)
            if line.startswith(b"('P',"):
                require(not due and winner is None, "skipped scheduled attempt or passed proof")
                serial += 1
                idx, x, y, level = P.fullmatch(line).groups()
                require(int(idx) == serial, "nonsequential admission")
                if serial <= common:
                    prefix.update(line)
                score = int(level)
                scores[str(score)] += 1
                parts = old.METRIC.search(line).groups()
                match = ".".join(x.decode() for x in parts) == FEATURE
                feature += match
                recent[serial] = (line, match)
                # The winner may be 64 admissions old, its parents up to 64 older.
                recent.pop(serial-129, None)
                if lazy:
                    if score:
                        pending.add(serial)
                    for parent in (int(x), int(y)) if x else ():
                        require(0 < parent < serial <= parent+64, "expired parent")
                        if parent in pending:
                            due.append(parent)
                            pending.remove(parent)
                    pending.discard(serial-64)
                else:
                    due.append(serial)
                continue
            idx, level, outcome, count = T.fullmatch(line).groups()
            birth = int(idx)
            require(due and due.pop(0) == birth and winner is None, "unexpected evaluation")
            outcomes[outcome.decode()] += 1
            tables += int(count)
            if int(level) >= 5:
                priced += recent[birth][1]
            if outcome == b"closed":
                _, _, parts, parents, _ = ast.literal_eval(recent[birth][0].decode())
                require(birth == r["birth"] and serial == r["attempts"] and
                        json.loads(json.dumps(parts)) == r["certificate"]["plan"],
                        "winning parent mismatch")
                winner = list(parents)
                for parent in parents:
                    ancestor = ast.literal_eval(recent[parent][0].decode())[2]
                    changes.append([f.name for f, a, b in zip(fields(Plan), ancestor, parts)
                                    if a != b])
    require(trace.hexdigest() == r["trace"] and serial == r["attempts"] and
            scores == r["scores"] and outcomes == r["counts"] and tables == r["tables"]
            and (winner is not None) == r["success"] and (not due or r["success"]),
            f"damaged tape {path}")
    return dict(feature=feature, priced_feature=priced, prefix=prefix.hexdigest(),
                common=common, winning_parents=winner, changed_fields=changes)


def inspect(job):
    events, run, common = job
    mode = "delete" if run["mask"] else "main"
    path = events / f"{mode}-{run['method']}-{run['seed']}.gz"
    if run["method"] in VARIANTS:
        data = variant_tape(path, run, common)
    else:
        hist = old.frequencies(path, run)
        data = dict(feature=hist["proposals"][FEATURE],
                    priced_feature=hist["priced_proposals"][FEATURE])
    return dict(method=run["method"], seed=run["seed"], mode=mode,
                trace=run["trace"], **data)


def slots(report):
    p = m15.protocol()
    require(report["protocol"] == fingerprint(), "wrong implementation or protocol")
    primary = {(r["method"], r["seed"]): r for r in report["runs"]}
    require(len(report["runs"]) == len(primary) and
            set(primary) == {(m, s) for m in METHODS for s in p["seeds"]} and
            all(r["mask"] is None for r in primary.values()), "wrong primary slots")
    masks = {k: r["certificate"]["reader"] for k, r in primary.items()
             if k[0] != "fresh_random" and r["success"]}
    audits = {(r["method"], r["seed"]): r["mask"] for r in report["audits"]}
    require(len(audits) == len(report["audits"]) and masks == audits, "wrong deletion slots")
    for s in p["seeds"]:
        observed = {r["probes"] for r in report["runs"]+report["audits"] if r["seed"] == s}
        require(len(observed) == 1, "mismatched presentations")
    for r in report["runs"]+report["audits"]:
        for idx, record in enumerate(r["records"], 1):
            require(record["id"] == idx and all(0 < j < idx for j in record["parents"]),
                    "invalid proof history")
        n = r["attempts"]
        deferred = r["method"] == "prefix_lazy"
        checks = sum(r["counts"].values())
        require(0 < r["cpu"] < p["slot_seconds"] and 0 < n <= p["max_attempts"] and
                (checks <= n if deferred else checks == n), "bad accounting")
        if r["method"] in VARIANTS:
            require(sum(r["scores"].values()) == n, "wrong number of scores")
        cert = r["certificate"]
        require(bool(cert) == r["success"] == (r["status"] == "proved") ==
                any(x["verdict"] == "proved" for x in r["records"]), "unproved success")
        if cert:
            edges = [(tuple(x), tuple(y), d) for x, y, d in cert["edges"]]
            price = potential(edges)
            require(cert["at"] == n and price is not None and accepts(cert["prices"]) and
                    project(price, cert["period"]) == cert["prices"] and
                    cert["reader"] != r["mask"], "invalid certificate")
    return primary


def matched(report, primary, records):
    indexed = {(h["mode"], h["method"], h["seed"]): h for h in records}
    require(len(indexed) == len(records) == len(report["runs"])+len(report["audits"]),
            "mismatched tape summaries")
    for r in report["runs"]+report["audits"]:
        h = indexed["delete" if r["mask"] else "main", r["method"], r["seed"]]
        require(h["trace"] == r["trace"] and
                0 <= h["priced_feature"] <= h["feature"] <= r["attempts"], "bad tape summary")
    for seed in range(8):
        left, right = [indexed["main", m, seed] for m in VARIANTS]
        require(left["prefix"] == right["prefix"] and
                left["common"] == right["common"] ==
                min(primary[m,seed]["attempts"] for m in VARIANTS), "different admissions")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--folder", type=Path, default=DEFAULT)
    parser.add_argument("--events", type=Path, help="read and check all local tapes")
    parser.add_argument("--programs", action="store_true", help="replay every winning program")
    args = parser.parse_args()
    report = json.loads((args.folder/"report.json").read_text())
    primary = slots(report)
    summary = args.folder / "tapes.json"
    if args.events:
        jobs = [(args.events, r, min(primary[m, r["seed"]]["attempts"] for m in VARIANTS)
                 if not r["mask"] else 0) for r in report["runs"]+report["audits"]]
        with ProcessPoolExecutor(max_workers=12) as pool:
            records = list(pool.map(inspect, jobs))
        matched(report, primary, records)
        if summary.exists():
            require(records == json.loads(summary.read_text()), "tape recheck differs")
        else:
            m15.dump(summary, records)
        print("All tapes and common prefixes verified:", len(records))
    records = json.loads(summary.read_text())
    matched(report, primary, records)
    if args.programs:
        for r in report["runs"] + report["audits"]:
            if r["success"]:
                old.reproduce(r)
        old.check_minimum(report["runs"])
    for method in METHODS:
        group = [r for r in report["runs"] if r["method"] == method]
        audits = [r for r in report["audits"] if r["method"] == method]
        logs = [r for r in records if r["mode"] == "main" and r["method"] == method]
        print(method, "proofs", sum(r["success"] for r in group),
              "seconds", round(sum(r["cpu"] for r in group), 3),
              "median", round(median(r["cpu"] for r in group), 3),
              "proposals", sum(r["attempts"] for r in group),
              "full calls", sum(sum(r["counts"].values()) for r in group),
              "tables", sum(r["tables"] for r in group),
              "feature", sum(r["feature"] for r in logs),
              "priced feature", sum(r["priced_feature"] for r in logs),
              "masked proofs", sum(r["success"] for r in audits), "/", len(audits))


if __name__ == "__main__":
    main()
