"""Command-line interface for python3 -m orbitlab."""

import argparse
import json
import sys
from contextlib import suppress
from decimal import Decimal
from pathlib import Path

from .analysis import DEFAULT_MAX_BITS, Analysis, Repetition, analyze
from .rules import Rule


TRACE_FORMAT = "orbit-lab.trace.v1"
MAX_COUNTER = 2**53 - 1  # JSON counters must also be exact for binary64 consumers.


def _unsigned(text):
    if not (text.isascii() and text.isdecimal()):
        raise argparse.ArgumentTypeError("expected a nonnegative decimal integer")
    # Exact conversion even beyond Python's default int/string digit limit.
    return int(Decimal(text))


def _counter(text):
    value = _unsigned(text)
    if value > MAX_COUNTER:
        raise argparse.ArgumentTypeError(f"analysis counters must be at most {MAX_COUNTER}")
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


def _report(name: str, result: Analysis, include_trace: bool) -> dict:
    event = result.witness
    witness = None
    if event is not None:
        witness = {"kind": result.stop_reason, "tick": event.tick, "value": str(Decimal(event.value))}
        if isinstance(event, Repetition):
            witness.update(entry_tick=event.entry_tick, period=event.period)

    report = {
        "format": "orbit-lab.analysis.v1", "rule": name,
        "seed": str(Decimal(result.seed)),
        "deadline": result.deadline, "horizon": result.horizon, "max_bits": result.max_bits,
        "answer": result.answer, "witness": witness, "stop_reason": result.stop_reason,
        "ticks": result.ticks, "last_state": str(Decimal(result.last_state)),
    }
    if include_trace:
        report["trace"] = {
            "format": TRACE_FORMAT, "rule": name,
            "states": [str(Decimal(state)) for state in result.states],
        }
    return report


def main():
    parser = argparse.ArgumentParser(prog="orbitlab", description="Trace and analyze exact integer rules.")
    commands = parser.add_subparsers(dest="command", required=True)
    trace = commands.add_parser("trace", help="emit one trace as JSON", allow_abbrev=False)
    analysis = commands.add_parser("analyze", help="check strict descent by a deadline", allow_abbrev=False)
    for command in (trace, analysis):
        command.add_argument("rule", type=Path, help="path to an orbit-lab.rule.v1 JSON file")
        command.add_argument("--seed", type=_unsigned, required=True, help="state at tick zero")
    trace.add_argument("--steps", type=_unsigned, required=True, help="number of updates")
    trace.add_argument("--max-bits", type=_unsigned,
                       help="positive state width limit including the seed (checked before output)")
    analysis.add_argument("--deadline", type=_counter, required=True, help="inclusive descent deadline")
    analysis.add_argument("--horizon", type=_counter, help="last tick to observe (default: deadline)")
    analysis.add_argument("--max-bits", type=_counter, default=DEFAULT_MAX_BITS,
                          help="stop at the first wider state (default: %(default)s bits)")
    analysis.add_argument("--max-steps", type=_counter, default=65_536,
                          help="refuse to execute more updates than this (default: %(default)s)")
    analysis.add_argument("--include-trace", action="store_true", help="include the observed M01 trace")

    command = parser
    try:
        args = parser.parse_args()
        command = analysis if args.command == "analyze" else trace
        rule = Rule.from_json(args.rule.read_text(encoding="utf-8"))
        if args.command == "analyze":
            result = analyze(rule.step, args.seed, args.deadline,
                             horizon=args.horizon, max_bits=args.max_bits, max_steps=args.max_steps)
            print(json.dumps(_report(rule.name, result, args.include_trace)), flush=True)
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
