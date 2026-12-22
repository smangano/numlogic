"""Replay in a clean process. A proof cannot choose its measurement or table."""

import json
import sys
from . import driver
from .__main__ import read
from .scanner import table
from .shapes import translate


def replay(data, program, packet):
    candidate = translate(program, table(data))
    if candidate is None:
        raise ValueError("the original program has no supported proof translation")
    return driver.check(candidate, packet)


if __name__ == "__main__":
    if len(sys.argv) != 4:
        sys.exit("usage: python3 -m oel.replay rows.json tree.json packet.json")
    try:
        print(json.dumps(replay(*[read(p) for p in sys.argv[1:]])))
    except (ValueError, OSError, RecursionError, RuntimeError) as exc:
        sys.exit(str(exc))
