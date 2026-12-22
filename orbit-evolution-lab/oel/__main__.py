"""Run each side of the M11 interface in a separate process."""

import argparse
import json
from pathlib import Path

from .driver import check, produce


def _unique(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("duplicate JSON key")
        result[key] = value
    return result


def _bad_number(_):
    raise ValueError("only integer JSON numbers are allowed")


def read(path):
    with Path(path).open("rb") as stream:
        data = stream.read(16*1024**2 + 1)
    if len(data) > 16*1024**2:
        raise ValueError("input exceeds 16 MiB")
    return json.loads(data.decode("utf-8"), object_pairs_hook=_unique,
                      parse_float=_bad_number, parse_constant=_bad_number)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="action", required=True)
    generate = commands.add_parser("produce")
    generate.add_argument("claim")
    generate.add_argument("--probe", type=int, action="append", default=[])
    verify = commands.add_parser("check")
    verify.add_argument("claim")
    verify.add_argument("packet")
    verify.add_argument("--dependency", action="append", default=[])
    args = parser.parse_args()
    try:
        claim = read(args.claim)
        if args.action == "produce":
            if any(x < 0 for x in args.probe):
                parser.error("probes must be natural numbers")
            result = produce(claim, args.probe)
        else:
            result = check(claim, read(args.packet), [read(p) for p in args.dependency])
        print(json.dumps(result, allow_nan=False, separators=(",", ":")))
    except (ValueError, OSError, RuntimeError, RecursionError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
