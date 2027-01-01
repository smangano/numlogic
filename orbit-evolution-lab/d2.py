#!/usr/bin/env python3
"""D2 programs, proof submissions and persistent mathematical memory."""

import argparse
import json
import sqlite3
import sys
from pathlib import Path

from oel import d2lang, d2lean, d2memory_cli, d2proof, d2proofmemory, d2screen, d2strengthen
from oel import d24, d24lang, d24lean, d25, d25b, d25bgen, d25c, d26
from oel import d27, d27history, d27lean, d27search, d28, d29, d210
from oel.__main__ import read

HERE = Path(__file__).resolve().parent
EXAMPLES = HERE / "examples/d2"


def fixtures():
    # Regression data only. Neither the symbolic rules nor the checker imports it.
    rows = [[0, 0], [1, 0], [2, 0], [3, 0], [2, 0],
            [2, 1], [4, 0], [4, 1], [2, 1], [3, 1]]
    yield "original", "Countdown", rows
    yield "broken", "Broken balance", rows[:2] + [[2, 1]] + rows[3:]
    yield "zero_drop", "Zero final potential", rows[:2] + [[2, 1], [3, 1]] + rows[4:]
    yield "reset", "Return to start", rows[:2] + [[0, 1]] + rows[3:]


def encode(data):
    return json.dumps(data, allow_nan=False, indent=2) + "\n"


def regression():
    """Freeze the first screened proposal before considering the three controls."""
    cases, requests = [], []
    program = None
    for key, label, rows in fixtures():
        sample = d2screen.screen(rows)
        if program is None:
            program = next((hit["program"] for hit in sample["hits"] if hit["op"] == "le"), None)
            if program is None:
                raise RuntimeError("no candidate for the countdown rule")
        claim = {"rows": rows, "start": 0, "program": program}
        potential, failed, reason = d2proof.derive(claim)
        packet = d2proof.propose(claim)
        requests.append((claim, packet))
        witness = None
        if packet["kind"] == "witness":
            seed = packet["seed"]
            witness = {"seed": seed, "orbit": d2proof.orbit(rows, 0, seed)}
        cases.append(dict(id=key, label=label, rows=rows, start=0, potential=potential,
                          failed=failed, reason=reason, witness=witness,
                          attempts=sample["attempts"], boundary=sample["boundary"],
                          survivors=len(sample["hits"])))
    source, verdicts = d2lean.replay(requests)
    if verdicts != ["proved", "refuted", "refuted", "refuted"]:
        raise RuntimeError("unexpected regression verdicts")
    for case, verdict in zip(cases, verdicts):
        case["verdict"] = verdict
    report = dict(format="oel.d2.report.v1", program=program, cases=cases)
    return {"report.json": encode(report), "Proof.lean": source,
            "claim.json": encode(requests[0][0]), "evidence.json": encode(requests[0][1])}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="action", required=True)
    d2memory_cli.parser(commands)
    exam = commands.add_parser("examine", help="offline examiner for two-stage Lean submissions")
    mode = exam.add_mutually_exclusive_group(required=True)
    mode.add_argument("--rule", type=Path, help="check an offline rule JSON file")
    mode.add_argument("--calibrate", action="store_true", help="rebuild controls and print the report")
    mode.add_argument("--audit", action="store_true", help="compare fresh calibration with saved results")
    mode.add_argument("--budget", type=int, metavar="PAIRS", help="quote 1 to 32 pairs offline")
    mode.add_argument("--plan", action="store_true", help="print the unfunded paired schedule")
    from oel.examdriver import SCENARIOS
    mode.add_argument("--dry-run", choices=SCENARIOS, help="exercise the fake Responses client offline")
    mode.add_argument("--ledger", type=Path, help="inspect a dry-run ledger and request journal")
    mode.add_argument("--prompts", action="store_true", help="print the original broad rule and finder prompts")
    mode.add_argument("--warmup-prompts", action="store_true", help="print the synthetic warm-up prompts")
    mode.add_argument("--meter-calibrate", action="store_true", help="print a fresh synthetic meter report")
    mode.add_argument("--meter-audit", action="store_true", help="recheck prompts and all seven client scenarios")
    mode.add_argument("--attempt", type=Path, help="replay a local transcript of up to four Lean turns")
    mode.add_argument("--history", type=Path, help="inspect a local attempt journal without running Lean")
    exam.add_argument("--journal", type=Path, help="local SQLite journal required for --attempt or --dry-run")
    exam.add_argument("--turns", type=int, help="rule turns for --budget (default 4)")
    exam.add_argument("--finder-turns", type=int, help="finder turns for --budget (default 2)")
    exam.add_argument("--bare", action="store_true", help="always use the basic proof library, even for fixtures")
    exam.add_argument("--search", type=Path, help="run an isolated Lean witness finder with the basic rule library")
    target = exam.add_mutually_exclusive_group()
    target.add_argument("--table", type=int, help="one public or synthetic target for --search")
    target.add_argument("--rung", choices=("pilot", "intermediate"), help="offline search panel")
    exam.add_argument("--expect-digest", help="require the SHA-256 from the previously accepted rule")
    exam.add_argument("--evidence", type=Path, help="finite data to open after the rule passes")
    window = commands.add_parser("price-window", help="D2.22d compare prices over sliding windows")
    mode = window.add_mutually_exclusive_group()
    mode.add_argument("--audit", action="store_true", help="replay all exclusions with Z3 and test the finite fits")
    mode.add_argument("--lean", action="store_true", help="check the general theorem, width and count witnesses")
    mode.add_argument("--run", action="store_true", help="fresh offline search to stdout, needs Z3 Python bindings")
    rediscover = commands.add_parser("rediscover", help="D2.22c reproduce the withheld-rule experiment")
    mode = rediscover.add_mutually_exclusive_group()
    mode.add_argument("--json", action="store_true", help="generate fresh offline search evidence")
    mode.add_argument("--lean", action="store_true", help="also check the learned and direct proofs")
    splits = commands.add_parser("splits", help="D2.22b check the guided memory comparison")
    mode = splits.add_mutually_exclusive_group()
    mode.add_argument("--audit", action="store_true", help="reconstruct the selected splits offline")
    mode.add_argument("--run", action="store_true", help="fresh timed local experiment to stdout")
    mode.add_argument("--lean", action="store_true", help="also replay all winning ceilings")
    baseline = commands.add_parser("baseline", help="D2.22 reproduce the public ceiling benchmark")
    mode = baseline.add_mutually_exclusive_group()
    mode.add_argument("--tasks", action="store_true", help="check and show the frozen list without running a method")
    mode.add_argument("--audit-sites", action="store_true", help="compare the source locations at the original base")
    mode.add_argument("--json", action="store_true", help="emit regenerated search evidence")
    mode.add_argument("--lean", action="store_true", help="also replay all ceilings and exclusions")
    depth = commands.add_parser("depth", help="D2.21 check the frozen 40338 depth search")
    mode = depth.add_mutually_exclusive_group()
    mode.add_argument("--lean", action="store_true", help="verify local laws and comparison failures")
    mode.add_argument("--external", action="store_true", help="also replay the independent library completion")
    mode.add_argument("--json", action="store_true", help="emit the regenerated evidence")
    for name, description in (("gate", "D2.16 check a proposal against a host-owned task"),
                              ("proofs", "D2.17 check definitions, lemmas and partial plans"),
                              ("credit", "D2.18 audit checked proof programs and compare plans"),
                              ("obligations", "D2.19 test lemma deletions and close proof obligations"),
                              ("search", "D2.20 find and verify commuting blocks and digit counters")):
        gate = commands.add_parser(name, help=description)
        selection = gate.add_mutually_exclusive_group()
        selection.add_argument("--task", type=Path, help="public task with one fixed goal")
        path_kind = "FILE" if name in ("credit", "obligations", "search") else "DIR"
        selection.add_argument("--write", type=Path, metavar=path_kind, help="save new offline controls")
        selection.add_argument("--check", type=Path, metavar=path_kind, help="repeat and compare the offline controls")
        gate.add_argument("--proposal", type=Path, help="one submission, with --task")
        if name in ("obligations", "search"):
            gate.add_argument("--answers", type=Path, help="answers to this proof's obligation IDs")
    local = commands.add_parser("proof-facts", help="D2.17 replay the window and lock controls")
    output = local.add_mutually_exclusive_group()
    output.add_argument("--write", type=Path, metavar="FILE", help="save the report to a new file")
    output.add_argument("--check", type=Path, metavar="FILE", help="rebuild and compare the report")
    transfer = commands.add_parser("transfer", help="D2.15 audit stock automation and proof transfer")
    output = transfer.add_mutually_exclusive_group()
    output.add_argument("--write", type=Path, metavar="DIR", help="save checked sources in a new directory")
    output.add_argument("--check", type=Path, metavar="DIR", help="rebuild and compare a saved result")
    schema = commands.add_parser("schema", help="D2.14 generate and replay the pricing argument")
    output = schema.add_mutually_exclusive_group()
    output.add_argument("--write", type=Path, metavar="DIR", help="save checked sources in a new directory")
    output.add_argument("--check", type=Path, metavar="DIR", help="rebuild and compare a saved result")
    ingredients = commands.add_parser("ingredients", help="D2.13 isolate reusable prefix definitions")
    inputs = ingredients.add_mutually_exclusive_group()
    inputs.add_argument("--task", help="JSON containing only rows and the goal cycles")
    inputs.add_argument("--check", help="reconstruct the saved regression and every control")
    ingredients.add_argument("--use", help="JSON containing just definition, for use with --task")
    ingredients.add_argument("--save-definition", type=Path, help="write a generated ingredient to a new file")
    ingredients.add_argument("--replay", action="store_true", help="audit each distinct price in Lean")
    ingredients.add_argument("--lean", type=Path, metavar="DIR", help="audit and export proofs to a new directory")
    directions = commands.add_parser("directions", help="D2.12 compare low-first and high-first readers on 14031")
    directions.add_argument("--check", help="rebuild every graph, check the evidence and compare with the archive")
    gaps = commands.add_parser("gaps", help="D2.11 first hits and 401-state bounds on 14031")
    gaps.add_argument("--check", required=True, help="validate the 400-row witness CSV")
    proof = gaps.add_mutually_exclusive_group()
    proof.add_argument("--replay", action="store_true", help="also replay the Lean certificates")
    proof.add_argument("--lean", type=Path, metavar="DIR", help="replay and export all modules to a new directory")
    cont = commands.add_parser("continuations", help="D2.10 reuse and transport of 14031 witnesses")
    action = cont.add_mutually_exclusive_group()
    action.add_argument("--check", help="rebuild the saved audit from D2.9")
    action.add_argument("--lift", type=int, nargs=2, metavar=("POSITION", "GAP"),
                        help="replay a gap witness after POSITION low zeros")
    cont.add_argument("--task", choices=d210.MODES, help="with --lift, defaults to route")
    for name, description in (("clocks", "D2.8 exhaustive clock search on the scanner census"),
                              ("routes", "D2.9 memory bounds for the two exits on 14031")):
        panel = commands.add_parser(name, help=description)
        panel.add_argument("--check", help="rebuild and verify the entire comparison")
        panel.add_argument("--replay", action="store_true", help="with --check, replay the Lean certificates")
        panel.add_argument("--lean", action="store_true", help="with --check, replay and export the Lean certificates")
    discover = commands.add_parser("discover-315", help="D2.7 finite-memory measurement search")
    discover.add_argument("--repeat", action="store_true", help="with --check, rerun search with SciPy")
    discover.add_argument("--lean", choices=d27search.POLICIES, help="with --check, export one Lean proof")
    history = commands.add_parser("history-regression", help="D2.7 synthetic history controls")
    for cmd in (discover, history):
        cmd.add_argument("--check", help="validate a saved report")
        cmd.add_argument("--replay", action="store_true", help="with --check, also replay proofs in Lean")
    fit = commands.add_parser("invent-train", help="D2.6 freeze measurement rules on A")
    test = commands.add_parser("invent-test", help="D2.6 compare the frozen rules on B")
    test.add_argument("training")
    test.add_argument("--z3", action="store_true", help="with --check, retest every UNSAT answer")
    for cmd in (fit, test):
        cmd.add_argument("--check", help="reconstruct this saved report")
        cmd.add_argument("--replay", action="store_true", help="also replay proofs when checking")
        cmd.add_argument("--workers", type=int, choices=range(1, 5), default=1)
    houdini = commands.add_parser("houdini", help="D2.5c fixed vocabulary and short proofs")
    houdini.add_argument("corpus")
    houdini.add_argument("--check", help="reconstruct recorded elimination and reduction steps")
    houdini.add_argument("--replay", action="store_true", help="with --check, replay short proofs in Lean")
    houdini.add_argument("--z3", action="store_true", help="with --check, retest all recorded UNSAT answers")
    houdini.add_argument("--lean", metavar="MACHINE", help="with --check, emit one checked Lean proof")
    houdini.add_argument("--alternative", action="store_true",
                         help="with --lean, select the supplementary no-helper certificate")
    houdini.add_argument("--workers", type=int, choices=range(1, 5), default=1)
    generate = commands.add_parser("generate", help="D2.5b machines with minimum clause counts")
    experiment = commands.add_parser("generated-learning", help="train and compare on D2.5b machines")
    for cmd in (generate, experiment):
        cmd.add_argument("plan")
        if cmd is experiment:
            cmd.add_argument("corpus")
        cmd.add_argument("--check", help="reconstruct an existing output file")
        cmd.add_argument("--replay", action="store_true", help="with --check, verify proofs in Lean")
        cmd.add_argument("--workers", type=int, choices=range(1, 5), default=1,
                         help="parallel independent Lean workspaces")
    trace = commands.add_parser("generated-trace", help="reconstruct one D2.5b history")
    trace.add_argument("corpus")
    trace.add_argument("report")
    trace.add_argument("machine")
    trace.add_argument("method", choices=d25.METHODS)
    trace.add_argument("replica", type=int)
    learn = commands.add_parser("learn", help="rank parents from the D2.4 proof histories")
    learn.add_argument("plan")
    level = learn.add_mutually_exclusive_group()
    level.add_argument("--check", help="reconstruct all training folds and decisions")
    level.add_argument("--models", action="store_true", help="fit only, without a new search")
    learn.add_argument("--replay", action="store_true", help="with --check, replay in Lean")
    evolve = commands.add_parser("evolve", help="search for D2.4 word invariants")
    evolve.add_argument("plan")
    mode = evolve.add_mutually_exclusive_group()
    mode.add_argument("--check", help="audit an existing report")
    mode.add_argument("--controls", help="check separate hand certificates without searching")
    evolve.add_argument("--replay", action="store_true", help="also replay recorded results in Lean")
    deletion = commands.add_parser("evolve-deletions", help="check all subsets of recorded winning clauses")
    deletion.add_argument("plan")
    deletion.add_argument("report")
    task = commands.add_parser("evolve-task", help="convert a D2.2 word inequality to a D2.4 task")
    task.add_argument("claim")
    task.add_argument("--name", required=True)
    certificate = commands.add_parser("evolve-proof", help="emit a checked D2.4 certificate in Lean")
    certificate.add_argument("task")
    certificate.add_argument("evidence", help="JSON containing a candidate or a refuting word")
    compare = commands.add_parser("proof-memory", help="compare direct, lookup and revisit policies")
    compare.add_argument("--journals", help="keep new SQLite journals in this directory")
    strengthen = commands.add_parser("strengthen", help="isolate weak goals and try stronger hypotheses")
    for exp in (compare, strengthen):
        exp.add_argument("plan", help="D2 word comparison plan")
        exp.add_argument("--check", help="verify a saved report instead of starting a new run")
        exp.add_argument("--replay", action="store_true", help="with --check, recheck the mathematics in Lean")
    single = commands.add_parser("strengthen-claim", help="try to strengthen a single weak inequality")
    single.add_argument("claim", help="D2 word law JSON")
    single.add_argument("--journal", help="record the attempt, hypothesis and conclusion in a new journal")
    single.add_argument("--lean", action="store_true", help="print checked Lean source instead of the search trace")
    run = commands.add_parser("eval", help="evaluate a program or the program in a claim")
    run.add_argument("program")
    run.add_argument("seed", help="natural number or a low-first bit string with --word")
    run.add_argument("--word", action="store_true", help="preserve the exact bit string")
    commands.add_parser("screen", help="test the small proposal panel").add_argument("table")
    commands.add_parser("propose", help="emit untrusted evidence").add_argument("claim")
    check = commands.add_parser("check", help="fresh Lean replay against a separate claim")
    check.add_argument("claim")
    check.add_argument("evidence")
    reg = commands.add_parser("regress", help="rebuild and compare all four controls")
    reg.add_argument("--write", action="store_true", help="replace the checked snapshots")
    args = parser.parse_args()
    try:
        if args.action == "examine":
            from oel import examcalibration as calibration, examiner
            if (args.turns is not None or args.finder_turns is not None) and args.budget is None:
                parser.error("--turns and --finder-turns require --budget")
            if bool(args.attempt or args.dry_run) != bool(args.journal):
                parser.error("use --journal with --attempt or --dry-run")
            if args.search and not (args.rule or args.attempt):
                parser.error("--search requires --rule or --attempt")
            if (args.bare or args.expect_digest is not None or args.evidence or
                    args.table is not None or args.rung) and not args.rule:
                parser.error("submission options require --rule")
            if (args.dry_run or args.ledger or args.prompts or args.warmup_prompts
                    or args.meter_calibrate or args.meter_audit):
                from oel import examdriver, exammeter, examprompts
                if args.dry_run:
                    report = examdriver.simulate(args.journal, args.dry_run)
                    print(encode(report), end="")
                    if report["status"] == "halted":
                        sys.exit(1)
                elif args.ledger:
                    print(encode(exammeter.inspect(args.ledger)), end="")
                elif args.prompts or args.warmup_prompts:
                    print(encode(examprompts.examples(warmup=args.warmup_prompts)), end="")
                elif args.meter_calibrate:
                    print(encode(examdriver.controls()), end="")
                else:
                    if examprompts.examples() != examiner.load(examiner.HERE/"prompts.json"):
                        raise ValueError("draft prompts changed")
                    if examprompts.examples(warmup=True) != examiner.load(examiner.HERE/"offline/prompts.json"):
                        raise ValueError("warm-up prompts changed")
                    if examdriver.controls() != examiner.load(examiner.HERE/"meter.json"):
                        raise ValueError("dry-run ledger changed")
                    print("Seven fake-client scenarios and all draft prompts matched. No model calls or spending.")
            elif args.attempt or args.history:
                from oel import examattempt
                if args.history:
                    print(encode(examattempt.history(args.history)), end="")
                else:
                    result = examattempt.attempt(args.attempt, args.journal, args.search)
                    print(encode(result), end="")
                    if not result["credit"]:
                        sys.exit(1)
            elif args.rule:
                result = examiner.submission(args.rule, args.evidence, args.expect_digest,
                                              search_path=args.search, table=args.table,
                                              rung=args.rung, bare=args.bare)
                print(encode(result), end="")
                if result["status"] not in ("accepted", "proved"):
                    sys.exit(1)
            elif args.plan:
                print(encode(calibration.plan()), end="")
            elif args.budget is not None:
                turns = calibration.BUDGET["ruleTurns"] if args.turns is None else args.turns
                finders = calibration.BUDGET["searchTurns"] if args.finder_turns is None else args.finder_turns
                amount = calibration.estimate(args.budget, turns, finders)
                print(f"Pairs {args.budget}, rule turn limit {turns}, finder turn limit {finders}, "
                      f"at most {calibration.ceiling(amount)}. "
                      "Estimate only. No model calls or spending.")
            else:
                result = calibration.run()
                if args.audit:
                    if result != examiner.load(examiner.HERE / "report.json"):
                        raise ValueError("examiner calibration changed")
                    print("24 public ceilings, one synthetic window and eight negative controls passed. "
                          "Independent search re-proved 13 of the 24 and rejected a corrupted witness. "
                          "Repaired proof, retained check and kernel refutation all passed.")
                else:
                    print(encode(result), end="")
            return
        if args.action == "price-window":
            from oel import d222d
            if args.run:
                from oel import d222dfind
                print(json.dumps(d222dfind.run(), sort_keys=True, separators=(",", ":")))
                return
            report = d222d.check()
            print(*d222d.summary(report), sep="\n")
            if args.audit:
                exclusions, controls, windows = d222d.audit(report)
                print(f"Z3 checked {exclusions} reader exclusions and {controls} controls. "
                      f"Replayed {windows} finite window comparisons.")
            if args.lean:
                from oel import d222d_lean
                print(f"Lean checked the generic theorems and {d222d_lean.replay(report)} concrete "
                      "claims (width, count and singleton direct witnesses).")
            return
        if args.action == "rediscover":
            from oel import d222c
            if args.json:
                print(d222c.encode(d222c.generate()), end="")
                return
            report = d222c.check()
            print(*d222c.summary(report), sep="\n")
            if args.lean:
                from oel import d222c_lean
                print(f"Lean replayed {d222c_lean.replay(report)} distinct certificates.")
            return
        if args.action == "splits":
            if args.run:
                from oel import d222brun, d222tasks
                print(d222tasks.render(d222brun.experiment()), end="")
                return
            from oel import d222b
            report = d222b.check()
            print(*d222b.summary(report), sep="\n")
            if args.audit:
                d222b.audit(report)
                print("Split witnesses, selected readers and control sizes verified.")
            if args.lean:
                print(f"Lean checked {d222b.replay(report)} ceilings with repetition.")
            return
        if args.action == "baseline":
            from oel import d222, d222tasks
            if args.audit_sites:
                d222tasks.audit_sites()
                print("D2.22 proof locations agree with the frozen list.")
                return
            if args.tasks or args.json:
                print(d222tasks.render(d222tasks.check() if args.tasks else d222.generate()), end="")
                return
            report = d222.check()
            print(*d222.summary(report), sep="\n")
            if args.lean:
                from oel import d222lean
                proofs, exclusions = d222lean.replay(report)
                print(f"Lean checked {proofs} ceilings with repetition and {exclusions} stride exclusions.")
                print("Separate review replay passed for 3 more formulas and 5 four-state readers.")
            return
        if args.action == "depth":
            from oel import d221
            if args.json:
                print(d221.render(d221.generate()), end="")
                return
            result = d221.check()
            for name, arm in result["arms"].items():
                print(f"{name}: {len(arm['fits'])} fits among {arm['tested']} encodings, "
                      f"gain {arm['fits'][0]['gain']}, "
                      f"{sum(c['x'] is not None for c in arm['challenges'])} comparisons refuted")
            print("Search verdict: partial. Both global score bounds need independent proof.")
            if args.lean or args.external:
                from oel import d221lean
                d221lean.replay(external=args.external)
                print("Lean checked both gains, the conditional reductions and the counterexamples.")
                if args.external:
                    print("Separate library replay verified both bounds, waiting and four-tick return.")
            return
        if args.action == "proof-facts":
            from oel import d217
            print(encode(d217.run(write=args.write, check=args.check, local=True)), end="")
            return
        if args.action in ("gate", "proofs", "credit", "obligations", "search"):
            from oel import d216, d217, d218, d219, d220
            driver = {"gate": d216, "proofs": d217, "credit": d218,
                      "obligations": d219, "search": d220}[args.action]
            if (args.task is None) != (args.proposal is None):
                parser.error("supply --task and --proposal together")
            if getattr(args, "answers", None) is not None:
                if not args.task:
                    parser.error("--answers requires --task and --proposal")
                result = driver.submit(read(args.task), read(args.proposal), read(args.answers))
            elif args.task:
                result = driver.submit(read(args.task), read(args.proposal))
            else:
                result = driver.run(write=args.write, check=args.check)
            print(encode(result), end="")
            return
        if args.action == "transfer":
            from oel import d215
            print(encode(d215.run(write=args.write, check=args.check)), end="")
            return
        if args.action == "schema":
            from oel import d214
            print(encode(d214.run(write=args.write, check=args.check)), end="")
            return
        if args.action == "ingredients":
            from oel import d213
            if args.use is not None and args.task is None:
                parser.error("--use requires --task")
            if args.save_definition and (args.task is None or args.use is not None):
                parser.error("--save-definition requires --task without --use")
            if args.task is not None:
                task = read(args.task)
                result = d213.solve(task) if args.use is None else d213.reuse(task, read(args.use))
                if args.replay or args.lean:
                    result["lean"] = d213.replay([result], args.lean)
                if args.save_definition:
                    term = d213.extract(result)
                    if term is None:
                        parser.error("no generated ingredient to export")
                    with args.save_definition.open("x", encoding="utf-8") as stream:
                        stream.write(encode(term))
            else:
                from oel import d213panel
                if args.check is not None:
                    result = d213panel.verify(read(args.check), replay=args.replay, export=args.lean)
                else:
                    result = d213panel.build()
                    if args.replay or args.lean:
                        n = d213.replay(result["cases"], args.lean)
                        print(f"Lean replayed {n} distinct certificates", file=sys.stderr)
            print(d213.encode(result), end="")
            return
        if args.action == "directions":
            from oel import d212
            if args.check:
                print(encode(d212.verify(read(args.check))), end="")
            else:
                print(d29.encode(d212.build()), end="")
            return
        if args.action == "gaps":
            from oel import d211, d211lean
            rows, summary = d211.verify(args.check)
            if args.replay or args.lean:
                sources = d211lean.replay(rows)
                summary.update(replayed=True, routeLowerBound=401, clockLowerBound=401)
                if args.lean:
                    args.lean.mkdir()
                    for name, source in sources.items():
                        (args.lean / (name + ".lean")).write_bytes(source.encode())
            print(encode(summary), end="")
            return
        if args.action == "continuations":
            if args.lift:
                print(encode(d210.example(*args.lift, mode=args.task or "route")), end="")
            elif args.task:
                raise ValueError("--task requires --lift")
            elif args.check:
                print(encode(d210.verify(read(args.check))), end="")
            else:
                print(d210.encode(d210.build()), end="")
            return
        if args.action in ("clocks", "routes"):
            experiment = d28 if args.action == "clocks" else d29
            if args.check:
                result = experiment.verify(read(args.check), replay=args.replay, export=args.lean)
                print(result if args.lean else encode(result), end="")
            elif args.replay or args.lean:
                raise ValueError("--replay and --lean require --check")
            else:
                print(experiment.encode(experiment.build()), end="")
            return
        if args.action == "discover-315":
            progress = lambda *xs: print(*xs, file=sys.stderr, flush=True)
            if not args.check:
                if args.lean or args.repeat:
                    raise ValueError("--lean and --repeat require --check")
                print(d25b.encode(d27.discover(progress=progress)), end="")
                return
            report = read(args.check)
            result = d27.verify(report, read(HERE / "examples/m14/315.json"),
                                replay=args.replay, repeat=args.repeat, progress=progress)
            if args.lean:
                winner = next(r["winner"] for r in report["runs"] if r["method"] == args.lean)
                if winner is None:
                    raise ValueError("no proof for selected method")
                emit = d27lean.render if result["replayed"] else d27lean.replay
                print(emit(winner["args"]), end="")
            else:
                print(encode(result), end="")
            return
        if args.action == "history-regression":
            if args.check:
                print(encode(d27history.verify(read(args.check), args.replay)), end="")
            else:
                print(d25b.encode(d27history.build(replay=True)), end="")
            return
        if args.action in ("invent-train", "invent-test"):
            if getattr(args, "z3", False) and not args.check:
                raise ValueError("--z3 requires --check")
            options = dict(workers=args.workers, replay=not args.check or args.replay,
                           progress=lambda *xs: print(*xs, file=sys.stderr, flush=True))
            saved = read(args.check) if args.check else None
            if args.check and type(saved) is not dict:
                raise ValueError("expected a D2.6 report")
            if args.action == "invent-train":
                result = d26.train(**options)
                if args.check:
                    d26._same(result, saved, "training ledger")
            else:
                result = d26.evaluate(read(args.training), saved=saved, recheck=args.z3, **options)
            if args.check:
                print(encode(dict(replay=args.replay, rechecked_z3=getattr(args, "z3", False),
                                  summary=result["summary"])), end="")
            else:
                print(d25b.encode(result), end="")
            return
        if args.action == "houdini":
            if args.alternative and not args.lean:
                raise ValueError("--alternative requires --lean")
            if (args.replay or args.z3 or args.lean) and not args.check:
                raise ValueError("--replay, --z3 and --lean require --check")
            corpus = read(args.corpus)
            options = dict(workers=args.workers,
                           progress=lambda *xs: print(*xs, file=sys.stderr, flush=True))
            if args.check:
                report = read(args.check)
                summary = d25c.verify(corpus, report, replay=args.replay, recheck=args.z3, **options)
                if args.lean:
                    jobs = [job for job in d25c.proofs(corpus, report, alternatives=args.alternative)
                            if job[0]["name"] == args.lean]
                    if len(jobs) != 1:
                        raise ValueError("no matching held-out certificate")
                    source = (d25c.replay_visible(jobs) if args.alternative
                              else d24lean.replay(jobs, with_grind=True)[0])
                    print(source, end="")
                else:
                    print(encode(summary), end="")
            else:
                print(d25b.encode(d25c.run(corpus, **options)), end="")
            return
        if args.action == "generated-trace":
            result = d25b.trace(read(args.corpus), read(args.report), args.machine,
                                args.method, args.replica)
            print(encode(result), end="")
            return
        if args.action in ("generate", "generated-learning"):
            if args.replay and not args.check:
                raise ValueError("--replay requires --check")
            def progress(*xs):
                print(*xs, file=sys.stderr, flush=True)
            plan = read(args.plan)
            options = dict(workers=args.workers, progress=progress)
            if args.action == "generate":
                if args.check:
                    corpus = read(args.check)
                    n = d25bgen.verify(plan, corpus, replay=args.replay, **options)
                    print(encode(dict(machines=len(corpus["cases"]), replayed=n)), end="")
                else:
                    corpus = d25bgen.generate(plan, progress)
                    d25bgen.prove(d25bgen.references(corpus), **options)
                    print(d25b.encode(corpus), end="")
            elif args.check:
                result = d25b.verify(plan, read(args.corpus), read(args.check),
                                     replay=args.replay, **options)
                print(encode(result), end="")
            else:
                print(d25b.encode(d25b.run(plan, read(args.corpus), **options)), end="")
            return
        if args.action == "learn":
            inputs = (read(args.plan), read(EXAMPLES / "evolution.json"),
                      read(EXAMPLES / "evolution-deletions.json"))
            if args.check:
                print(encode(d25.verify(*inputs, read(args.check), replay=args.replay)), end="")
            elif args.replay:
                raise ValueError("--replay requires --check")
            elif args.models:
                print(encode(d25.train(*inputs)), end="")
            else:
                print(d24.encode(d25.run(*inputs)), end="")
            return
        if args.action == "evolve-deletions":
            print(encode(d24.deletions(read(args.plan), read(args.report))), end="")
            return
        if args.action == "evolve-task":
            print(encode(d24lang.from_claim(args.name, read(args.claim))), end="")
            return
        if args.action == "evolve-proof":
            print(d24lean.replay([(read(args.task), read(args.evidence))])[0], end="")
            return
        if args.action == "evolve":
            plan = read(args.plan)
            if args.check:
                print(encode(d24.verify(plan, read(args.check), replay=args.replay)), end="")
            elif args.replay:
                raise ValueError("--replay requires --check")
            elif args.controls:
                print(encode(d24.controls(plan, read(args.controls))), end="")
            else:
                def report_progress(run):
                    print(run["task"], run["seed"], run["method"], len(run["log"]),
                          "attempts", file=sys.stderr, flush=True)
                print(d24.encode(d24.run(plan, report_progress)), end="")
            return
        if args.action == "strengthen-claim":
            row, source = d2strengthen.solve(read(args.claim), journal=args.journal)
            if args.lean and source is None:
                raise ValueError("the goal is open, no proof source is available")
            print(source if args.lean else encode(row), end="")
            return
        if args.action in ("proof-memory", "strengthen"):
            plan = read(args.plan)
            experiment = d2proofmemory if args.action == "proof-memory" else d2strengthen
            if args.check:
                if getattr(args, "journals", None):
                    raise ValueError("--journals is for new runs only")
                result = experiment.verify(plan, read(args.check), replay=args.replay)
            elif args.replay:
                raise ValueError("--replay requires a saved report via --check")
            elif args.action == "strengthen":
                result = d2strengthen.run(plan)
            else:
                def progress(method, i):
                    print(f"{method} completed proposal {i}", file=sys.stderr, flush=True)
                result = d2proofmemory.run(plan, args.journals, progress)
            print(encode(result), end="")
            return
        if args.action == "memory":
            result = d2memory_cli.run(args, EXAMPLES, fixtures)
            print(encode(result), end="")
            if isinstance(result, dict) and result.get("status") in ("error", "rejected"):
                raise SystemExit(1)
            return
        if args.action == "regress":
            files = regression()
            if args.write:
                EXAMPLES.mkdir(parents=True, exist_ok=True)
            for name, text in files.items():
                path = EXAMPLES / name
                if args.write:
                    path.write_bytes(text.encode())
                elif path.read_bytes() != text.encode():
                    raise ValueError(f"stale snapshot: {name}")
            for c in json.loads(files["report.json"])["cases"]:
                print(c["id"], c["verdict"], c["reason"])
            return
        if args.action == "eval":
            if args.word:
                if len(args.seed) > 4096 or set(args.seed) - set("01"):
                    raise ValueError("expected at most 4096 low-first bits")
                bits = [b == "1" for b in args.seed]
            else:
                seed = int(args.seed)
                if seed < 0 or seed.bit_length() > 4096:
                    raise ValueError("expected a natural of at most 4096 bits")
                bits = d2proof.bits(seed)
            program = read(args.program)
            if type(program) is dict and ("program" in program or "law" in program):
                d2proof.validate_claim(program)
                program = program.get("law", program.get("program"))
            trace = []
            value = d2lang.evaluate(program, bits, trace=trace)
            result = {"value": value, "trace": trace}
        elif args.action == "screen":
            data = read(args.table)
            if type(data) is not dict or set(data) != {"rows", "start"}:
                raise ValueError("expected rows and start")
            result = d2screen.screen(data["rows"], data["start"])
        elif args.action == "propose":
            result = d2proof.propose(read(args.claim))
        else:
            claim = read(args.claim)
            _, verdicts = d2lean.replay([(claim, read(args.evidence))])
            result = {"verdict": verdicts[0], "goal": "law_on_all_words"
                      if "law" in claim else "zero_at_input_width"}
        print(encode(result), end="")
    except (ValueError, OSError, RuntimeError, RecursionError, sqlite3.Error) as err:
        parser.error(str(err))


if __name__ == "__main__":
    main()
