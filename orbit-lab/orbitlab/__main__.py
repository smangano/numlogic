"""Command-line interface for python3 -m orbitlab."""

import argparse
import json
from decimal import Decimal
from pathlib import Path

from .rules import Rule


def _unsigned(text):
    if not (text.isascii() and text.isdecimal()):
        raise argparse.ArgumentTypeError("expected a nonnegative decimal integer")
    # Exact conversion even beyond Python's default int/string digit limit.
    return int(Decimal(text))


def main():
    parser = argparse.ArgumentParser(prog="orbitlab", description="Trace exact integer rules.")
    commands = parser.add_subparsers(required=True)
    trace = commands.add_parser("trace", help="emit one trace as JSON", allow_abbrev=False)
    trace.add_argument("rule", type=Path, help="path to an orbit-lab.rule.v1 JSON file")
    trace.add_argument("--seed", type=_unsigned, required=True, help="state at tick zero")
    trace.add_argument("--steps", type=_unsigned, required=True, help="number of updates")
    args = parser.parse_args()

    try:
        rule = Rule.from_json(args.rule.read_text(encoding="utf-8"))
        states = rule.trace(args.seed, args.steps)
        result = {
            "format": "orbit-lab.trace.v1",
            "rule": rule.name,
            "states": [str(Decimal(n)) for n in states],
        }
    except (OSError, ValueError, OverflowError, RecursionError) as exc:
        trace.error(f"{args.rule}: {exc}")
    print(json.dumps(result))


if __name__ == "__main__":
    main()
