"""Regenerate or audit the top-window calculation for scanner 1611.

From the repository root run python3 -B experiments/SmallMachine1611Table.py
to print the fields in the Lean file. Add --verify to compare them and
check the distinction between predecessors and cyclic windows.
"""
import argparse
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "claude/review/checks"))
from top_window import game
from show import dec, step


def ranks(graph):
    """Remove sinks synchronously. The last removal occurs on round 16."""
    alive = set(graph)
    result = dict.fromkeys(graph, 0)
    for i in range(1, len(graph) + 1):
        removed = {w for w in alive if alive.isdisjoint(graph[w])}
        if not removed:
            break
        result.update(dict.fromkeys(removed, i))
        alive -= removed
    return result, alive


def packed_fields(result):
    packed = sum(result[w] << (5 * i) for i, w in enumerate(sorted(result)))
    return ",\n".join(f"    0x{(packed >> s) % (1 << 320):080x}"
                      for s in reversed(range(0, 8192*5, 320)))


def cyclic_windows(graph, alive):
    """Inside the surviving graph, test for a positive-length return."""
    cyclic = set()
    for start in alive:
        todo = list(graph[start] & alive)
        seen = set()
        while todo:
            v = todo.pop()
            if v == start:
                cyclic.add(start)
                break
            if v not in seen:
                seen.add(v)
                todo.extend((graph[v] & alive) - seen)
    return cyclic


def top(x):
    return x >> (x.bit_length() - 14)


def verify(result, alive, graph):
    source = (ROOT / "lean/SmallMachine1611Table.lean").read_text()
    embedded = source.split("private def packed : Nat := [\n")[1].split("\n  ]")[0]
    assert embedded == packed_fields(result)
    assert len(alive) == 579 and max(result.values()) == 16
    assert [w for w in result if result[w] == 16] == [12266]
    core = cyclic_windows(graph, alive)
    assert len(core) == 72
    print(f"{len(result)-len(alive)} forced, {len(alive)-len(core)} transient survivors,"
          f" {len(core)} cyclic windows")

    table = dec(1611, 3)
    wide_source = (ROOT / "lean/SmallMachineWideCycles.lean").read_text()
    wide = int(re.search(r"def seed1611 :=\s+(0x\w+)", wide_source)[1], 16)
    covered = set()
    for seed, period in ((18446, 8), (73790, 8), (wide, 16)):
        x = seed
        words = []
        for _ in range(period):
            assert x not in words
            words.append(x)
            x = step(table, 3, x)
        assert x == seed
        covered.update(map(top, words))
        print(f"width {seed.bit_length()}, period {period}, top windows {list(map(top, words))}")
    assert covered <= core and len(covered) == 12

    x = 49064
    for t in range(16):
        assert x.bit_length() == 16
        x = step(table, 3, x)
    assert x == 108884
    x = 4
    for t in range(262):
        if t in (257, 258, 261):
            print(f"t={t}, x={x}, width={x.bit_length()}, window={top(x)}")
            assert (x.bit_length(), top(x)) == {
                257: (64, 9479), 258: (64, 14220), 261: (65, 13918)
            }[t]
        x = step(table, 3, x)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", action="store_true")
    graph = {w: {v for v, d in moves if d == 0} for w, moves in game(1611, 14).items()}
    result, alive = ranks(graph)
    if parser.parse_args().verify:
        verify(result, alive, graph)
    else:
        print(packed_fields(result))
