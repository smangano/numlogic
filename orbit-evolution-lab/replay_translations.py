"""Replay sampled translation survivors with Claude's independent scanner.

Usage: python3 -B replay_translations.py FILE.jsonl [FILE.jsonl ...]
Checks the reported records on the two finite grids only. It cannot detect
omitted records or certify any law at other lengths.
"""
import argparse
import itertools
import json
from functools import lru_cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "claude" / "machines"))
from show import dec, step


@lru_cache(maxsize=32)
def scanner(code):
    table = dec(code, 3)
    # step waits for a silent tail. Check the project's two-zero flush
    # contract for every starting state before trusting an input code.
    for state in range(3):
        for _ in range(2):
            state, _bit = table[state, 0]
        if table[state, 0][1]:
            raise ValueError(f"scanner {code} has a nonsilent tail")
    return table


@lru_cache(maxsize=131072)
def tick(code, x):
    return step(scanner(code), 3, x)


def pack(lengths):
    # Reversing the low-first list always puts a run of ones first.
    return int("".join("10"[i % 2] * n
                       for i, n in enumerate(reversed(lengths))), 2)


def replay(record):
    if type(record) is not dict or set(record) != {"code", "start", "stride", "ticks", "delta"}:
        raise ValueError("expected code, start, stride, ticks and delta")
    code, ticks = record["code"], record["ticks"]
    start, stride, delta = record["start"], record["stride"], record["delta"]
    if type(code) is not int or not 0 <= code < 6**6:
        raise ValueError("invalid scanner code")
    if type(ticks) is not int or not 1 <= ticks <= 8:
        raise ValueError("invalid tick count")
    for seq in (start, stride, delta):
        if (type(seq) is not list or not 2 <= len(seq) <= 5 or len(seq) != len(start)
                or any(type(v) is not int for v in seq)):
            raise ValueError("expected equal-length integer vectors of length 2 to 5")
    free = [s for s in stride if s]
    if len(free) < 2 or len(set(free)) != 1 or free[0] not in (2, 3, 4):
        raise ValueError("expected at least two variable runs with one common stride")
    for n, s in zip(start, stride):
        valid = (1 <= n <= s or 9 <= n <= 8+s or (s == 2 and n in (3, 4, 7, 8)))
        if not (valid if s else n in (1, 2)):
            raise ValueError(f"invalid minimum {n} for stride {s}")
    if not any(delta) or any(n+d < 1 for n, d in zip(start, delta)):
        raise ValueError("expected a nonzero change preserving positive lengths")
    if sum(delta) > ticks:
        raise ValueError("predicted growth exceeds one bit per tick")

    count = 0
    for grid in ((0, 1), (0, 7, 16)):
        for indices in itertools.product(*(grid if s else (0,) for s in stride)):
            if len(grid) == 3 and not any(indices):
                continue  # The two grids share the minimum point.
            lengths = tuple(n+s*i for n, s, i in zip(start, stride, indices))
            seed = pack(lengths)
            actual = seed
            for _ in range(ticks):
                actual = tick(code, actual)
            expected = pack(tuple(n+d for n, d in zip(lengths, delta)))
            if actual != expected:
                raise ValueError(f"{code} after {ticks} ticks on {lengths} (seed {seed}) "
                                 f"gave {actual}, predicted {expected}")
            count += 1
    return count


def unique_keys(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("duplicate JSON key")
    return obj


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("files", type=Path, nargs="+")
    records = comparisons = 0
    for path in parser.parse_args().files:
        line = 0
        try:
            with path.open("rb") as stream:
                while raw := stream.readline(4097):
                    line += 1
                    if len(raw) > 4096:
                        raise ValueError("record exceeds 4096 bytes")
                    comparisons += replay(json.loads(raw.decode(), object_pairs_hook=unique_keys))
                    records += 1
        except (OSError, ValueError, RecursionError) as exc:
            sys.exit(f"{path}:{line}: {exc}")
    print(f"{records} records, {comparisons} sampled comparisons passed")


if __name__ == "__main__":
    main()
