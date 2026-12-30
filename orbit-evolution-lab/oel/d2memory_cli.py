"""Local command interface for D2.3. No command accepts a user-supplied verdict."""

import json
from pathlib import Path
import sys

from . import (d2audit, d2counteraudit, d2counterexamples, d2demo, d2journal, d2memory,
               d2pairs, d2receipt, d2response)
from .__main__ import _bad_number, _unique, read


def parser(commands):
    mem = commands.add_parser("memory", help="save, reuse and replay mathematical work")
    sub = mem.add_subparsers(dest="operation", required=True)

    def command(name, help_text):
        p = sub.add_parser(name, help=help_text)
        p.add_argument("database", help="local SQLite journal")
        return p

    init = command("init", "create a new empty journal")
    init.add_argument("--bytes", type=int, default=d2journal.DEFAULT_BYTES, help="logical byte budget")
    command("demo", "create and check an illustrated journal of fourteen events")
    restore = command("restore", "replay a JSON checkpoint and resume in a new journal")
    restore.add_argument("snapshot")
    restore.add_argument("--head", help="require this previously recorded head")
    restore.add_argument("--bytes", type=int, default=d2journal.DEFAULT_BYTES)
    note = command("note", "record a hypothesis or observation without proof status")
    note.add_argument("text")
    note.add_argument("--parent", type=int, action="append", default=[])
    note.add_argument("--title", required=True)
    note.add_argument("--origin", required=True)
    for op in ("save", "attempt", "compose", "weaken", "respond"):
        p = command(op, {"save": "save a typed program", "attempt": "try a claim in Lean",
                         "respond": "select a new comparison using an earlier failure",
                         "weaken": "derive ≤ from a direct proof of < or = on the same word folds",
                         "compose": "derive a word inequality from two earlier proofs"}[op])
        p.add_argument("--title", required=True)
        p.add_argument("--origin", required=True, help="person, generator or run identifier")
        if op in ("respond", "weaken"):
            p.add_argument("event", type=int)
        elif op == "compose":
            p.add_argument("left", type=int)
            p.add_argument("right", type=int)
        else:
            p.add_argument("file", help="program JSON" if op == "save" else "claim JSON")
            p.add_argument("--parent", type=int, action="append", default=[], help="idea lineage")
            p.add_argument("--use", nargs=3, metavar=("EVENT", "HELPER", "ALIAS"),
                           help="import one helper plus its dependencies into a draft")
        if op == "attempt":
            p.add_argument("--evidence", help="external D2.2 packet for the completed claim")
            p.add_argument("--responds-to", type=int, help="check this relation on an earlier failure")
    for op in ("protect", "release"):
        p = command(op, f"{op} one saved definition")
        p.add_argument("event", type=int)
        p.add_argument("name")
        p.add_argument("--origin", required=True, help="reviewer identity, Sal for release")
        p.add_argument("--reason", required=True)
        if op == "protect":
            p.add_argument("--partner", required=True, help="predicted future use")
    show = command("show", "retrieve an event or one field for reuse")
    show.add_argument("event", type=int)
    show.add_argument("--field", choices=("program", "draft", "claim", "packet", "witness"))
    for op in ("list", "library", "export"):
        p = command(op, {"list": "search history", "library": "catalogue helpers and imports",
                         "export": "write a history prefix to standard output"}[op])
        p.add_argument("--at", type=int, help="last included event")
        if op == "export":
            p.add_argument("--replay", action="store_true", help="attach a fresh Lean replay report")
        if op == "list":
            p.add_argument("--status")
            p.add_argument("--search", default="")
    verify = sub.add_parser("verify", help="check an exported JSON file offline")
    verify.add_argument("snapshot")
    verify.add_argument("--head", help="require this previously recorded head")
    verify.add_argument("--replay", action="store_true", help="recheck every proof and refutation in Lean")
    verify.add_argument("--receipt", action="store_true", help="with --replay, print the annotated snapshot")
    compare = sub.add_parser("compare", help="check matched searches with and without one retained update")
    compare.add_argument("snapshot")
    compare.add_argument("plan", help="frozen scanner, helpers, seeds and proposal budget")
    compare.add_argument("--check", help="recompute and compare with this saved report")
    words = sub.add_parser("counterexamples", help="run or audit matched word filters")
    words.add_argument("plan", help="D2 word comparison plan")
    words.add_argument("--check", help="audit a saved report instead of timing the experiment")
    words.add_argument("--replay", action="store_true", help="with --check, replay every distinct proof and witness in Lean")


def summary(e):
    return {k: e[k] for k in ("seq", "id", "title", "origin", "status", "failed", "reason",
                             "parents", "uses", "premises", "elapsed_ms", "response") if k in e}


def library(events):
    """Collapse renamed definitions while retaining every occurrence and import."""
    pins = d2memory.protected(events)
    entries = {}
    for e in events:
        for h in e["helpers"]:
            key = h["id"]
            row = entries.setdefault(key, dict(id=key, protected=key in pins, occurrences=[],
                                               dependencies=h["dependencies"], imports=[]))
            row["occurrences"].append(dict(seq=e["seq"], name=h["name"], used=h["used"]))
        if e["uses"]:
            entries[e["helper_id"]]["imports"].append(
                dict(source=e["uses"][0], seq=e["seq"], alias=e["alias"], status=e["status"]))
    return list(entries.values())


def run(args, examples, fixtures):
    op = args.operation
    if op == "counterexamples":
        plan = read(args.plan)
        if args.check:
            return d2counteraudit.verify(plan, read(args.check), replay=args.replay)
        if args.replay:
            raise ValueError("--replay needs a saved report via --check")

        def progress(i, n):
            print(f"Completed {i}/{n} proposals across all methods", file=sys.stderr, flush=True)
        report = d2counterexamples.run(plan, progress)
        report["analysis"] = d2counteraudit.analyze(report)
        return report
    if op in ("verify", "restore", "compare"):
        with Path(args.snapshot).open("rb") as stream:
            data = stream.read(32*1024**2 + 1)
        if len(data) > 32*1024**2:
            raise ValueError("snapshot exceeds 32 MiB")
        snapshot = json.loads(data.decode(), object_pairs_hook=_unique, parse_float=_bad_number,
                              parse_constant=_bad_number)
        if op == "restore":
            return d2audit.restore(snapshot, args.database, head=args.head, budget=args.bytes)
        if op == "compare":
            report = d2pairs.compare(snapshot, read(args.plan))
            if not args.check:
                return report
            if not d2audit.same(report, read(args.check)):
                raise ValueError("comparison differs from the recomputed report")
            return dict(head=report["head"], checked=len(report["checked"]),
                        pairs=len(report["cases"])*len(report["seeds"]))
        if args.receipt:
            if not args.replay:
                raise ValueError("--receipt requires --replay")
            return d2receipt.replayed_copy(snapshot, head=args.head)
        return d2audit.verify(snapshot, replay=args.replay, head=args.head)
    path = args.database
    if op == "init":
        d2journal.initialize(path, args.bytes)
        return dict(database=path, budget=args.bytes)
    if op == "demo":
        return d2audit.verify(d2demo.build(path, examples, fixtures))
    with d2memory.Memory(path) as mem:
        if op == "show":
            item = mem.get(args.event)
            return item if args.field is None else item[args.field]
        if op in ("list", "library", "export"):
            snap = mem.snapshot(args.at)
            if op == "export":
                if args.replay:
                    return d2receipt.replayed_copy(snap)
                d2audit.verify(snap)
                return snap
            if op == "library":
                return library(snap["events"])
            return [summary(e) for e in snap["events"]
                    if (not args.status or args.status == e["status"])
                    and args.search.casefold() in " ".join(
                        [e["title"], e["origin"], e["reason"], e["failed"] or ""]
                        + [h["name"] for h in e["helpers"]]).casefold()]
        if op in ("protect", "release"):
            return summary(mem.review(op, args.event, args.name, origin=args.origin,
                                      reason=args.reason, partner=getattr(args, "partner", "")))
        opts = dict(origin=args.origin, title=args.title)
        if op == "note":
            return summary(mem.note(args.text, parents=args.parent, **opts))
        if op == "compose":
            return summary(mem.compose(args.left, args.right, **opts))
        if op == "weaken":
            return summary(mem.weaken(args.event, **opts))
        if op == "respond":
            new = d2response.suggest(mem.get(args.event))
            return summary(mem.attempt(new, parents=[args.event], responds_to=args.event, **opts))
        if args.use:
            opts["use"] = (int(args.use[0]), *args.use[1:])
        opts["parents"] = args.parent
        data = read(args.file)
        if op == "save":
            return summary(mem.save(data, **opts))
        if args.evidence is not None:
            opts["evidence"] = read(args.evidence)
            if opts["evidence"] is None:
                raise ValueError("expected evidence, got null")
        return summary(mem.attempt(data, responds_to=args.responds_to, **opts))
