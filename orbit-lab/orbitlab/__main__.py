"""Command-line interface for python3 -m orbitlab."""

import argparse
import json
import sqlite3
import sys
from contextlib import nullcontext, suppress
from decimal import Decimal
from pathlib import Path
from shutil import copyfile, copyfileobj
from tempfile import TemporaryDirectory, TemporaryFile

from .analysis import DEFAULT_MAX_BITS, analyze
from .comparison import compare
from .generator import GeneratorConfig, generate_pair
from .manifest import MAX_COUNTER, RunPlan, read_json, replay_export
from .reports import TRACE_FORMAT, analysis_report, exact_json
from .rules import Rule
from .store import export_pair, inspect_run, resume_run, start_run


def _unsigned(text):
    if not (text.isascii() and text.isdecimal()):
        raise argparse.ArgumentTypeError("expected a nonnegative decimal integer")
    # Exact conversion even beyond Python's default int/string digit limit.
    return int(Decimal(text))


def _counter(text):
    value = _unsigned(text)
    if value > MAX_COUNTER:
        raise argparse.ArgumentTypeError(f"counters must be at most {MAX_COUNTER}")
    return value


def _write_trace(name, states):
    # Keep the stream buffered so a reader such as head can stop a long run.
    write = sys.stdout.write
    write('{"format": "' + TRACE_FORMAT + '", "rule": ' + json.dumps(name) + ', "states": [')
    for tick, state in enumerate(states):
        if tick:
            write(", ")
        write(f'"{Decimal(state)}"')
    write("]}\n")
    sys.stdout.flush()


def _compare(args):
    if args.cutoff - 2 > args.max_seeds:
        raise ValueError("requested seed range exceeds --max-seeds per rule")
    if args.generate is not None:
        if args.rules:
            raise ValueError("supply two rule files or --generate, not both")
        config = GeneratorConfig.from_json(args.generate.read_text(encoding="utf-8"))
        index = args.index if args.index is not None else 0
        parent, child = generate_pair(config, index)
    else:
        if len(args.rules) != 2 or args.index is not None:
            raise ValueError("provide two rule files or --generate CONFIG [--index N]")
        parent, child = (Rule.from_json(path.read_text(encoding="utf-8")) for path in args.rules)
    report = compare(parent, child, args.cutoff, args.deadline, small_cutoff=args.small_cutoff,
                     horizon=args.horizon, max_bits=args.max_bits, max_steps=args.max_steps,
                     focus_seed=args.focus_seed, evidence_limit=args.evidence_limit,
                     stop_on_reject=args.stop_on_reject)
    if args.generate is not None:
        report["generator"] = {"config": config.to_dict(), "index": index}
    return report


def _run_commands(commands):
    proofs = commands.add_parser("proofs", allow_abbrev=False,
                                 help="collect checked C/P proof attempts and compare G, B and O locally")
    proofs.add_argument("output", type=Path, help="new run directory, or existing run with --resume")
    mode = proofs.add_mutually_exclusive_group()
    mode.add_argument("--phase", choices=("controls", "development"), help="default: controls")
    mode.add_argument("--evaluate", type=Path, metavar="DEVELOPMENT",
                      help="open reserved groups with a completed development plan")
    mode.add_argument("--resume", action="store_true", help="continue with the saved settings")
    proofs.add_argument("--seconds", type=float, help="CPU allowance per search, default: calibrate on controls")
    proofs.add_argument("--max-new", type=_counter, help="pause after this many new scanners including width passes")
    proofs.add_argument("--ensembles", action="store_true", default=None,
                        help="also compare random forests and gradient boosting (requires scikit-learn)")
    fit = commands.add_parser("proof-fit", allow_abbrev=False,
                              help="refit locally on saved development labels without repeating proof searches")
    fit.add_argument("development", type=Path)
    fit.add_argument("--output", type=Path, required=True)
    fit.add_argument("--ensembles", action="store_true")
    explain = commands.add_parser("explain", allow_abbrev=False,
                                  help="explain an M05 witness or verify an exported record")
    case = explain.add_mutually_exclusive_group(required=True)
    case.add_argument("--pair", type=_counter, metavar="N", help="one of the 82 retained M05 pair numbers")
    case.add_argument("--check", type=Path, metavar="FILE", help="check mathematical claims from the supplied rules")
    case.add_argument("--verify", type=Path, metavar="FILE", help="require exact replay from the pinned M05 data")
    explain.add_argument("--no-proof", action="store_true", help="omit growth arguments from the report")
    explain.add_argument("--output", type=Path, help="new directory for report.md, witness.json and check_witness.py "
                         "(default: print Markdown)")
    observe = commands.add_parser("observe", allow_abbrev=False,
                                  help="measure blind and source-visible policies on the M05 development pool")
    source = observe.add_mutually_exclusive_group(required=True)
    source.add_argument("--quick", action="store_const", dest="mode", const="quick",
                        help="replay the first 128 eligible pairs")
    source.add_argument("--full", action="store_const", dest="mode", const="full",
                        help="replay all 20,000 eligible pairs")
    source.add_argument("--records", type=Path, help="reuse an unchanged M05 quick or full JSON Lines export")
    observe.add_argument("--output", type=Path, required=True, help="new directory for the measurements")
    baseline = commands.add_parser("historical", allow_abbrev=False,
                                   help="verify the feedback-1219 development sample")
    mode = baseline.add_mutually_exclusive_group(required=True)
    mode.add_argument("--quick", action="store_true", help="check the first 128 eligible pairs")
    mode.add_argument("--full", action="store_true", help="check all 20,000 eligible pairs")
    mode.add_argument("--pair", type=_counter, metavar="N", help="compare both versions for one eligible pair (1–20000)")
    baseline.add_argument("--check-all", action="store_true",
                          help="also run the general comparison engine on every eligible pair in --quick or --full")
    baseline.add_argument("--output", type=Path, help="new portable summary or diagnostic JSON file")
    baseline.add_argument("--records", type=Path, help="new JSON Lines file of all checked pairs in edit order")
    for name, help_text in (("run", "start a new SQLite run"), ("resume", "continue a saved run")):
        new = name == "run"
        cmd = commands.add_parser(name, help=help_text, allow_abbrev=False,
                                  description=help_text if new else
                                  "Resume with saved settings. Supplied inputs and budgets must match.")
        cmd.add_argument("database", type=Path)
        cmd.add_argument("rules", nargs="*", type=Path, help="two neighboring rule files")
        cmd.add_argument("--generate", type=Path, metavar="CONFIG", help="indexed generator configuration")
        cmd.add_argument("--count", type=_counter, help="number of proposals starting at index 0 (default: 1)")
        cmd.add_argument("--batch-size", type=_counter, help="proposals per atomic commit (default: 1)")
        cmd.add_argument("--max-batches", type=_counter, help="pause after this many additional batches")
        cmd.add_argument("--cutoff", type=_counter, required=new, help="exclusive upper seed bound")
        cmd.add_argument("--small-cutoff", type=_counter, help="smaller cutoff for hit eligibility")
        cmd.add_argument("--stop-on-reject", action=argparse.BooleanOptionalAction, default=None,
                         help="skip the large test on a definite small-range failure")
        cmd.add_argument("--evidence-limit", type=_counter, metavar="N",
                         help="retain the first N misses and N unknowns per rule (default: all)")
        if not new:
            cmd.add_argument("--allow-runtime-change", action="store_true",
                             help="record a changed interpreter or driver for subsequent proposals")
        cmd.add_argument("--deadline", type=_counter, required=new, help="inclusive descent deadline")
        cmd.add_argument("--horizon", type=_counter, help="last observed tick (default: deadline)")
        cmd.add_argument("--focus-seed", type=_counter, help="record this focus for all proposals")
        cmd.add_argument("--max-bits", type=_counter, help="state width limit (default: 8192)")
        cmd.add_argument("--max-steps", type=_counter, help="maximum horizon (default: 65536)")
        cmd.add_argument("--max-seeds", type=_counter, help="maximum starts per rule (default: 65536)")
    inspect = commands.add_parser("inspect", help="show status, checkpoint and totals", allow_abbrev=False)
    inspect.add_argument("database", type=Path)
    export = commands.add_parser("export", help="export one committed proposal", allow_abbrev=False)
    export.add_argument("database", type=Path)
    export.add_argument("--index", type=_counter, required=True, help="zero-based proposal index")
    export.add_argument("--output", type=Path, help="new JSON file (default: stdout)")
    replay = commands.add_parser("replay", help="verify one export without SQLite", allow_abbrev=False)
    replay.add_argument("file", type=Path)
    replay.add_argument("--max-seeds", type=_counter, default=65_536, help="local limit on starts per rule")
    replay.add_argument("--max-steps", type=_counter, default=65_536, help="local limit on horizon")


def _write_history(result, output):
    """One line per saved pair so notebook fixtures still have readable diffs."""
    if "rows" not in result:
        output.write(exact_json(result) + "\n")
        return
    output.write("{\n")
    for key, value in result.items():
        if key != "rows":
            output.write(f'  "{key}": {exact_json(value)},\n')
    output.write('  "rows": [\n')
    output.write(",\n".join("    " + exact_json(row, compact=True) for row in result["rows"]))
    output.write("\n  ]\n}\n")


def _historical(args):
    from .historical import replay

    paths = [path.resolve() for path in (args.output, args.records) if path is not None]
    if len(set(paths)) != len(paths):
        raise ValueError("--output and --records need separate files")
    for path in paths:
        if path.exists() or not path.parent.is_dir():
            raise ValueError(f"use a new file in an existing directory: {path}")
    mode = "quick" if args.quick else "full" if args.full else "pair"
    with (TemporaryFile() if args.records else nullcontext()) as records:
        result = replay(mode, pair=args.pair, records=records, check_all=args.check_all)
        if args.output:
            with args.output.open("x", encoding="utf-8") as output:
                _write_history(result, output)
        if args.records and result["verified"]:
            records.seek(0)
            with args.records.open("xb") as output:
                copyfileobj(records, output)
    if "rows" in result:
        result = {k: result[k] for k in ("verified", "quick", "counts", "comparisons_checked", "rejections",
                                        "followup_counts", "records_sha256", "phase_ms")}
    print(exact_json(result), flush=True)
    return 0 if result["verified"] else 1


def _explain(args):
    from . import check_witness

    if args.check is not None or args.verify is not None:
        if args.no_proof or args.output is not None:
            raise ValueError("--no-proof and --output require --pair")
        record = read_json((args.check or args.verify).read_text(encoding="utf-8"))
        if args.check is not None:
            print(exact_json(check_witness.check(record)))
        else:
            from .explanations import verify

            verify(record)
            print(exact_json({"verified": True, "number": record["number"]}))
        return
    from .explanations import explain
    from .witness_markdown import markdown

    output = args.output
    if output is not None and (output.exists() or output.is_symlink() or not output.parent.is_dir()):
        raise ValueError("use a new output directory in an existing parent directory")
    record = explain(args.pair, include_proof=not args.no_proof)
    report = markdown(record)
    if output is None:
        print(report, end="")
        return
    with TemporaryDirectory(prefix=".orbitlab-explain-", dir=output.parent) as work:
        directory = Path(work) / "case"
        directory.mkdir()
        data = json.dumps(record, indent=2, ensure_ascii=False)
        (directory / "witness.json").write_text(data + "\n", encoding="utf-8")
        (directory / "report.md").write_text(report, encoding="utf-8")
        copyfile(check_witness.__file__, directory / "check_witness.py")
        directory.rename(output)


def _run_action(args):
    if args.command == "replay":
        return replay_export(read_json(args.file.read_text(encoding="utf-8")),
                             max_steps=args.max_steps, max_seeds=args.max_seeds)
    if args.command == "inspect":
        return inspect_run(args.database)
    if args.command == "export":
        document = export_pair(args.database, args.index)
        if args.output is None:
            return document
        data = exact_json(document)
        with args.output.open("x", encoding="utf-8") as output:
            output.write(data + "\n")
        return None
    settings = {k: v for k, v in vars(args).items()
                if k not in ("command", "database", "generate", "rules", "max_batches") and v is not None}
    if args.generate is not None:
        if args.rules:
            raise ValueError("supply two rules or --generate, not both")
        settings["source"] = GeneratorConfig.from_json(args.generate.read_text(encoding="utf-8"))
    elif args.rules:
        if len(args.rules) != 2:
            raise ValueError("expected two neighboring rule files")
        settings["source"] = tuple(Rule.from_json(p.read_text(encoding="utf-8")) for p in args.rules)
    if args.command == "resume":
        return resume_run(args.database, max_batches=args.max_batches, **settings)
    if "source" not in settings:
        raise ValueError("provide two rule files or --generate CONFIG")
    settings.setdefault("count", 1)
    return start_run(args.database, RunPlan(**settings), max_batches=args.max_batches)


def main():
    parser = argparse.ArgumentParser(prog="orbitlab", description="Explore exact integer rules and replay saved runs.")
    commands = parser.add_subparsers(dest="command", required=True)
    trace = commands.add_parser("trace", help="emit one trace as JSON", allow_abbrev=False)
    analysis = commands.add_parser("analyze", help="check strict descent by a deadline", allow_abbrev=False)
    comparison = commands.add_parser("compare", help="check two neighboring rules on a seed range",
                                     allow_abbrev=False)
    for command in (trace, analysis):
        command.add_argument("rule", type=Path, help="path to an orbit-lab.rule.v1 JSON file")
        command.add_argument("--seed", type=_unsigned, required=True, help="state at tick zero")
    trace.add_argument("--steps", type=_unsigned, required=True, help="number of updates")
    trace.add_argument("--max-bits", type=_unsigned,
                       help="positive state width limit including the seed (checked before output)")
    for command in (analysis, comparison):
        command.add_argument("--deadline", type=_counter, required=True, help="inclusive descent deadline")
        command.add_argument("--horizon", type=_counter, help="last tick to observe (default: deadline)")
        command.add_argument("--max-bits", type=_counter, default=DEFAULT_MAX_BITS,
                             help="stop at the first wider state (default: %(default)s bits)")
    analysis.add_argument("--max-steps", type=_counter, default=65_536,
                          help="guard on actual updates (default: %(default)s)")
    analysis.add_argument("--include-trace", action="store_true", help="include the observed M01 trace")
    comparison.add_argument("rules", nargs="*", type=Path, help="parent and child rule files")
    comparison.add_argument("--generate", type=Path, metavar="CONFIG", help="generate one pair instead")
    comparison.add_argument("--index", type=_counter, help="zero-based generated pair index (default: 0)")
    comparison.add_argument("--cutoff", type=_counter, required=True, help="test all seeds 2 <= x < cutoff")
    comparison.add_argument("--small-cutoff", type=_counter, help="also check eligibility on this smaller range")
    comparison.add_argument("--stop-on-reject", action="store_true",
                            help="skip the large test on a definite small-range failure")
    comparison.add_argument("--focus-seed", type=_counter, help="include both observed traces from this seed")
    comparison.add_argument("--max-steps", type=_counter, default=65_536,
                            help="maximum allowed horizon, checked before the sweep (default: %(default)s)")
    comparison.add_argument("--evidence-limit", type=_counter, metavar="N",
                            help="summarize with the first N misses and N unknowns per rule (N >= 1, default: all)")
    comparison.add_argument("--max-seeds", type=_counter, default=65_536,
                            help="guard on the number of seeds per rule (default: %(default)s)")
    _run_commands(commands)

    command = parser
    try:
        args = parser.parse_args()
        command = commands.choices[args.command]
        if args.command in ("proofs", "proof-fit"):
            from . import proof_run

            if args.command == "proofs":
                result = proof_run.run(args.output, phase=args.phase, seconds=args.seconds,
                                       ensembles=args.ensembles, max_new=args.max_new,
                                       evaluate=args.evaluate, resume=args.resume)
            else:
                result = proof_run.fit(args.development, args.output, args.ensembles)
            print(json.dumps(result, allow_nan=False), flush=True)
            return
        if args.command == "explain":
            return _explain(args)
        if args.command == "observe":
            from .observation_run import run_observers

            report = run_observers(args.output, mode=args.mode, records=args.records)
            print(exact_json(report), flush=True)
            return
        if args.command == "historical":
            return _historical(args)
        if args.command == "compare":
            print(exact_json(_compare(args)), flush=True)
            return
        if args.command not in ("trace", "analyze"):
            report = _run_action(args)
            if report is not None:
                print(exact_json(report), flush=True)
            return
        rule = Rule.from_json(args.rule.read_text(encoding="utf-8"))
        if args.command == "analyze":
            result = analyze(rule.step, args.seed, args.deadline,
                             horizon=args.horizon, max_bits=args.max_bits, max_steps=args.max_steps)
            print(json.dumps(analysis_report(rule.name, result, args.include_trace)), flush=True)
            return
        if args.max_bits is not None:
            # Replay this immutable rule after checking it. A width failure must
            # leave stdout empty, even on runs too long to buffer in memory.
            for _ in rule.iter_trace(args.seed, args.steps, max_bits=args.max_bits):
                pass
        _write_trace(rule.name, rule.iter_trace(args.seed, args.steps))
    except BrokenPipeError:
        # Don't retry a failed flush during interpreter shutdown.
        with suppress(BrokenPipeError):
            sys.stdout.close()
        return 1
    except MemoryError:
        command.exit(2, f"{command.prog}: out of memory. Reduce the step count or state width.\n")
    except KeyboardInterrupt:
        command.exit(130, f"{command.prog}: interrupted\n")
    except (OSError, ValueError, OverflowError, RecursionError, sqlite3.Error) as exc:
        command.exit(2, f"{command.prog}: {exc}\n")


if __name__ == "__main__":
    sys.exit(main())
