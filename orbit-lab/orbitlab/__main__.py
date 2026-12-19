"""Command-line interface for python3 -m orbitlab."""

import argparse
import json
import sys
from contextlib import suppress
from decimal import Decimal
from pathlib import Path

from .rules import Rule


def _unsigned(text):
    if not (text.isascii() and text.isdecimal()):
        raise argparse.ArgumentTypeError("expected a nonnegative decimal integer")
    # Exact conversion even beyond Python's default int/string digit limit.
    return int(Decimal(text))


def _write_trace(name, states):
    # Keep the stream buffered so a reader such as head can stop a long run.
    write = sys.stdout.write
    write('{"format": "orbit-lab.trace.v1", "rule": ' + json.dumps(name) + ', "states": [')
    for tick, state in enumerate(states):
        if tick:
            write(", ")
        write(f'"{Decimal(state)}"')
    write("]}\n")
    sys.stdout.flush()


def main():
    parser = argparse.ArgumentParser(prog="orbitlab", description="Trace exact integer rules.")
    commands = parser.add_subparsers(required=True)
    trace = commands.add_parser("trace", help="emit one trace as JSON", allow_abbrev=False)
    trace.add_argument("rule", type=Path, help="path to an orbit-lab.rule.v1 JSON file")
    trace.add_argument("--seed", type=_unsigned, required=True, help="state at tick zero")
    trace.add_argument("--steps", type=_unsigned, required=True, help="number of updates")
    trace.add_argument("--max-bits", type=_unsigned,
                       help="positive state width limit including the seed (checked before output)")

    try:
        args = parser.parse_args()
        rule = Rule.from_json(args.rule.read_text(encoding="utf-8"))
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
        trace.exit(2, "orbitlab trace: out of memory. Reduce the step count or state width.\n")
    except (OSError, ValueError, OverflowError, RecursionError) as exc:
        trace.exit(2, f"orbitlab trace: {exc}\n")


if __name__ == "__main__":
    sys.exit(main())
