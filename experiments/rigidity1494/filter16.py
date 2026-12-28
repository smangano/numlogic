"""Generate or check the one-sided depth-16 filter and simulation in Lean.

Reuse the packed depth-15 table as input. The proof checks every
transition and invokes depth15_accepted for the preceding layer.
Run with --write to regenerate the sources or no flag to byte-compare.
"""

import argparse

from deep_filter import LEAN
from filter15 import SIXTEEN, append_layer, modules


def generate(previous, write):
    current = append_layer(previous)
    for suffix, source in modules(previous, current, size=32768, layer=SIXTEEN):
        path = LEAN / f"{SIXTEEN.module}{suffix}.lean"
        data = source.encode("utf-8")
        if write:
            path.write_bytes(data)
        elif path.read_bytes() != data:
            raise SystemExit(f"{path.name} differs from generated data")
        print(f"{path.name} matches generated data")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O. Generation uses assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate the Lean tables")
    args = parser.parse_args()
    from blind15 import DEAD, T
    generate((T, DEAD), args.write)
