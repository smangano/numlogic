"""Private dispatch for a trusted calibration parent. No worker flags in claims."""

import json
import sys

from . import weighted_kernel
from .__main__ import read


def command(action, *args):
    return [sys.executable, "-B", "-m", "oel._worker", action,
            *weighted_kernel.worker_args(), *args]


def main(action, args):
    if action == "replay":
        from .replay import replay
        with weighted_kernel.worker(args[:-3]):
            print(json.dumps(replay(*(read(path) for path in args[-3:]))))
    elif action == "fixed":
        from .fixed import replay
        with weighted_kernel.worker(args):
            print(replay(*json.load(sys.stdin)))
    elif action == "slot":
        from .engine import slot
        from .generate import canonical
        with weighted_kernel.worker(args):
            print(canonical(slot(**json.load(sys.stdin))))
    else:
        raise ValueError("unknown calibration task")


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2:])
