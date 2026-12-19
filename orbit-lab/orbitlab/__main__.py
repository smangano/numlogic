"""Command-line interface for python3 -m orbitlab."""

import argparse
import json
import sys
from contextlib import suppress
from decimal import Decimal
from pathlib import Path

from .analysis import DEFAULT_MAX_BITS, analyze
from .comparison import compare
from .generator import GeneratorConfig, generate_pair
from .reports import TRACE_FORMAT, analysis_report, exact_json
from .rules import Rule


MAX_COUNTER = 2**53 - 1  # JSON counters must also be exact for binary64 consumers.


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
                     focus_seed=args.focus_seed, evidence_limit=args.evidence_limit)
    if args.generate is not None:
        report["generator"] = {"config": config.to_dict(), "index": index}
    return report


def main():
    parser = argparse.ArgumentParser(prog="orbitlab", description="Trace, analyze and compare exact integer rules.")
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
    comparison.add_argument("--focus-seed", type=_counter, help="include both observed traces from this seed")
    comparison.add_argument("--max-steps", type=_counter, default=65_536,
                            help="maximum allowed horizon, checked before the sweep (default: %(default)s)")
    comparison.add_argument("--evidence-limit", type=_counter, metavar="N",
                            help="summarize with the first N misses and N unknowns per rule (N >= 1, default: all)")
    comparison.add_argument("--max-seeds", type=_counter, default=65_536,
                            help="guard on the number of seeds per rule (default: %(default)s)")

    command = parser
    try:
        args = parser.parse_args()
        command = commands.choices[args.command]
        if args.command == "compare":
            print(exact_json(_compare(args)), flush=True)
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
    except (OSError, ValueError, OverflowError, RecursionError) as exc:
        command.exit(2, f"{command.prog}: {exc}\n")


if __name__ == "__main__":
    sys.exit(main())
