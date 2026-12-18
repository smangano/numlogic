"""Reproduce the selected Lean checks and examples in Collatz after the last input bit.

Run with Python 3 and the repo's pinned Lean toolchain. Use --examples-only
for the numerical checks alone. The large solver and width runs are separate.
"""

import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
MODULES = """
BooleanShifts BooleanExtensions BooleanRegeneration BooleanExhaustion
CollatzVisitBudget CollatzPairPascal CollatzPairCertificate CollatzOrderBounds
CollatzNaturalApprox CollatzGrayGaps CollatzTiltedDensity CollatzUniversalReturn
CollatzZeroTail CollatzAdaptiveMemory
""".split()
THEOREMS = """
BooleanMachine.increment_escapes
BooleanMachine.shiftLeft_escapes_iff
BooleanMachine.parityShift_periodic_iff
BooleanMachine.notebook_eq_collatz
BooleanMachine.parity_bijective
BooleanMachine.alternating_extension_iff
BooleanMachine.light_blocks_hit
BooleanMachine.Encoder.unbounded_memory
BooleanMachine.exhaustion_values
BooleanMachine.post_exhaustion_invariant
BooleanMachine.Regeneration.event_runs
BooleanMachine.Regeneration.all_words
CollatzVisitBudget.drop_of_visits
CollatzVisitBudget.visits_iff_collatz
CollatzPairPascal.five_rows
CollatzPairCertificate.odd_seed
CollatzOrderBounds.finite_repeat
CollatzOrderDichotomy.sublinear_iff_repeat
CollatzNaturalApprox.close_failures
CollatzGrayGaps.triple_extend
CollatzMersenneOddBudget.descent_of_odd_budget
CollatzTiltedDensity.power_saving
CollatzUniversalReturn.unrestricted_return_iff_collatz
CollatzZeroTail.barrier_in_every_width
CollatzAdaptiveMemory.many_states
""".split()


def orbit(x, ticks):
    values = [x]
    for _ in range(ticks):
        x = (3*x + 1)//2 if x % 2 else x//2
        values.append(x)
    return values


def first_drop(path):
    return next((i for i, x in enumerate(path) if x < path[0]), None)


def events(values):
    return sum(x % 4 == 3 for x in values)


def examples():
    if not __debug__:
        raise RuntimeError("Use Python without -O to enable the numerical checks")
    assert orbit(7, 4)[-2:] == [26, 13]
    words = []
    for width in range(2, 17, 2):
        tail = orbit(2**width - 1, width + 5)[width+3:]
        assert tail[0] == (9**(width//2)-1)//8
        word = "".join(str(x % 2) for x in tail)
        print(f"Width {width:2d}   State {tail[0]:7d}   Word {word}")
        words.append(word)
    assert words == "101 010 110 001 100 011 111 000".split()
    assert 190**27 < 2**43 * 63**27
    late = []
    for x in range(2, 63):
        path = orbit(x, 59)
        drop = first_drop(path)
        assert drop is not None
        if drop > 43:
            late.append((x, events(path[:43]), drop))
    assert late == [(27, 21, 59), (31, 21, 56), (47, 20, 54)]
    assert orbit(27, 12)[6:] == [107, 161, 242, 121, 182, 91, 137]
    assert orbit(19682, 4) == [19682, 9841, 14762, 7381, 11072]
    assert orbit(19683, 4) == [19683, 29525, 44288, 22144, 11072]

    rows = []
    for z in range(1024):
        path = orbit((z+1)*2**43-1, 215)
        assert path[43] == (z+1)*3**43-1
        rows.append((events(path[43:86]), first_drop(path)))
        if z == 0:
            assert events(path[:43]) == 42 and path[203] == 8067171651803
    assert rows[0] == (8, 203)
    assert sum(v <= 11 for v, t in rows) == 603
    assert sum(t is not None and t <= 172 for v, t in rows) == 639
    print("All numerical examples passed. The large width runs are separate.")


def audit(directory):
    env = dict(os.environ, LEAN_PATH=str(directory))
    built = set()

    def lean(*args, **kwargs):
        return subprocess.run(["lean", *args], cwd=LEAN, env=env,
                              text=True, check=True, **kwargs)

    def build(module):
        if module in built:
            return
        source = LEAN / (module + ".lean")
        for dep in re.findall(r"^import\s+(\w+)", source.read_text(), re.MULTILINE):
            if dep != "Std":
                build(dep)
        print(f"Building {module}", flush=True)
        lean("-o", directory / (module + ".olean"), source.name)
        built.add(module)

    version = lean("--version", stdout=subprocess.PIPE).stdout
    print(version.strip())
    if "version 4.29.0," not in version:
        raise RuntimeError("Use the Lean 4.29.0 toolchain selected by lean-toolchain")
    for module in MODULES:
        build(module)
    query = "".join(f"import {m}\n" for m in MODULES)
    query += "".join(f"#print axioms {t}\n" for t in THEOREMS)
    report = lean("--stdin", input=query, stdout=subprocess.PIPE).stdout
    print(report, end="")
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for name in THEOREMS:
        match = re.search(r"'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]", report)
        if not match or set(match.group(1).split(", ")) - allowed:
            raise RuntimeError(f"Check the axiom report for {name}")
    print(f"{len(built)} modules compiled, {len(THEOREMS)} declarations checked.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--examples-only", action="store_true")
    args = parser.parse_args()
    examples()
    if not args.examples_only:
        with tempfile.TemporaryDirectory() as work:
            audit(Path(work))
