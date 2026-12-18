"""Rebuild the home reduction and first-return proofs, then replay all words.

Run from the repo root with python3 -B claude/machines/audit_home.py.
Use --replay alone for just the independent Python checks.
Use --bridges FILE to also check the output of switch_home 5 47.
"""
import argparse
import ast
from pathlib import Path
import re

from audit_alternative import ROOT, build, LEAN
from audit_returns import MODULES as DEPS
from switch_credit import program, replay
from switch_loops.loops import step

CHECKS = {
    "Minimize": """spin_many packed rotate packed_odd at_most_three lower branch
        at_most_two at_most_one_odd_offset""",
    "MinimizeEven": "two packed_two",
    "Home": """next even odd reduce all_iff pack_lt unpack code_lt
        distinguish injective affordable""",
    "Phase": "left output right adjacent barrier even_power",
    "First": "Away.path Away.copies amplify sound high",
    "Original": "verified first profitable blocks",
}
MODULES = DEPS + """Launch Burst Recursive Program Guard Spacing Stream Repay
Reserve""".split() + list(CHECKS)
THEOREMS = [f"SmallMachine{module}.{name}" for module, names in CHECKS.items()
            for name in names.split()]


def away(k, x, word, y, weight):
    here = x
    for a in word:
        assert here != 0
        here, _ = step(here, a, 1 << k)
    end, bits = replay(k, word, x)
    assert here == end == y and sum(bits)-len(word) == weight


def examples():
    data = (LEAN / "SmallMachineOriginal.lean").read_text()
    rows = re.findall(r"^  \| (\d+) => ⟨(.*?)⟩$", data, flags=re.MULTILINE)
    assert [int(i) for i, _ in rows] == list(range(5, 48))
    for index, row in rows:
        k = int(index)
        stem, x, c, out, z, u, lap, g, back, v = ast.literal_eval(row)
        assert tuple(stem) == program(k)
        y, bits = replay(k, stem)
        assert x == y > 0 and c == sum(bits)-len(stem) > 0
        assert z > 0 and 1 <= len(lap) <= 9 and g > 0
        away(k, x, out, z, u)
        away(k, z, lap, z, g)
        away(k, z, back, 0, v)
        laps = max(0, (-(c+u+v))//g + 1)
        gain = c+u+v+laps*g
        assert gain > 0
        away(k, x, out+lap*laps+back, 0, gain-c)
        if k in (5, 6, 46, 47):
            print(f"k={k}, endpoint {x}, credit {c}, base {z}, weights "
                  f"{u}, {g}, {v}, {laps} laps give final credit {gain}")
    print(f"Replayed {len(rows)} unmodified programs and first returns.")


def bridges(path):
    text = path.read_text()
    rows = re.findall(r"^k=(\d+) packed=(\d+) .* bridges=(\d+) PASS$", text, re.M)
    assert [int(k) for k, _, _ in rows] == list(range(5, 48))
    total = 0
    for k, n, b in rows:
        assert int(n) == 3 << (int(k)//2)
        paths = re.findall(rf"^k={k} bridge (\d+) -> 0: ([01]+)$", text, re.M)
        assert len(paths) == int(b)
        for start, word in paths:
            assert replay(int(k), list(map(int, word)), int(start))[0] == 0
            total += 1
    print(f"Replayed {total} bridge paths from the C++ log.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions to run this check.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true")
    parser.add_argument("--bridges", type=Path)
    args = parser.parse_args()
    examples()
    if args.bridges:
        bridges(args.bridges)
    if not args.replay:
        build(MODULES, THEOREMS, ("Home", "Phase", "Original"))
