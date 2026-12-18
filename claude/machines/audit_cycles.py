"""Rebuild the cycling proofs and check their coverage of the p3b holdouts.

Run with Python 3 and the repository's pinned Lean. All compilation outputs
are isolated in a temporary directory.
"""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LEAN = ROOT / "lean"
GENERATORS = {"width_credit": "Credit", "cost": "Cost"}
THEOREMS = """
SmallMachineCycling.census
SmallMachineCycling.every_code
SmallMachineCycling.handoff
SmallMachineColumn.one_extra
SmallMachineWindows.two_rules
SmallMachinePermutation.bijection
SmallMachinePermutation.escapes_iff
SmallMachinePermutation.scan_formula
SmallMachinePermutation.tick_formula
SmallMachinePermutation.separated
SmallMachinePermutation.no_uniform_growth
SmallMachineWideCycles.cycle_1611
SmallMachineWideCycles.cycle_20358
SmallMachineWideCycles.cycle_28707
""".split()


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def generate():
    for script, family in GENERATORS.items():
        data = subprocess.check_output(
            [sys.executable, "-B", HERE / (script + ".py"), "--lean"], cwd=ROOT)
        lean = LEAN / f"SmallMachine{family}Cases.lean"
        require(data == lean.read_bytes(), f"Generated file differs from {lean.name}")
        print(f"Regenerated {lean.name}", flush=True)


def build(path):
    env = dict(os.environ, LEAN_PATH=str(path))

    def compile_modules(names):
        for suffix in names.split():
            name = "SmallMachine" + suffix
            print(f"Checking {name}", flush=True)
            subprocess.run(["lean", "-o", path / (name + ".olean"), name + ".lean"],
                           env=env, cwd=LEAN, check=True)

    compile_modules("Slow Pump Bound Growth Regular Cost Credit")
    # The two large generated tables can be checked independently.
    with ThreadPoolExecutor(max_workers=2) as pool:
        cost = pool.submit(compile_modules, "CostCases")
        credit = pool.submit(compile_modules, "CreditCases")
        compile_modules("Permutation WideCycles Windows")
        cost.result()
        credit.result()
    compile_modules("Column Cycling")


def inspect(path):
    query = """import SmallMachineCycling
import SmallMachinePermutation
import SmallMachineWideCycles
import SmallMachineWindows
"""
    query += "".join(f"#print axioms {name}\n" for name in THEOREMS)
    query += """#eval toString [SmallMachineCycling.certified, SmallMachineCycling.candidates,
  SmallMachineCycling.remaining, SmallMachineCredit.witnesses.map Prod.fst,
  SmallMachineCost.witnesses.map SmallMachineCost.Cert.c, SmallMachineColumn.codes]
"""
    result = subprocess.check_output(["lean", "--stdin"], input=query, cwd=ROOT,
                                     env=dict(os.environ, LEAN_PATH=str(path)), text=True)
    *reports, output = result.splitlines()
    require(len(reports) == len(THEOREMS), f"Unexpected Lean output\n{result}")
    allowed = {"propext", "Quot.sound", "Classical.choice"}
    for name, line in zip(THEOREMS, reports):
        print(line)
        prefix = f"'{name}' depends on axioms: ["
        require(line == f"'{name}' does not depend on any axioms" or
                (line.startswith(prefix) and line.endswith("]") and
                 set(line[len(prefix):-1].split(", ")) <= allowed), line)
    return json.loads(json.loads(output))


def compare(certified, candidates, remaining, credit, cost, column):
    rows = (HERE / "p3b.txt").read_text().splitlines()
    expected = [int(line.split()[0]) for line in rows if line.endswith(" None")]
    require(len(expected) == len(set(expected)) == 100, "Expected 100 distinct p3b holdouts")
    require(candidates == expected, "Lean candidates differ from p3b.txt")
    require(sorted(certified + remaining) == sorted(expected), "Unmatched or duplicate code")
    require(cost + credit + column == certified, "Certificate groups differ")
    print(f"Credit {len(credit)}, Cost {len(cost)}, Column {len(column)}")
    print(f"{len(certified)} of the {len(candidates)} holdouts have Lean cycling proofs.")
    print("Unresolved", *remaining)


if __name__ == "__main__":
    generate()
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory)
        build(path)
        compare(*inspect(path))
