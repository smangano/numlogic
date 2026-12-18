"""Check the escape proof files and reconcile the results with Claude's lists.

Use Python 3 and the repo's pinned Lean from the repository root.
All builds take place in a temporary directory.
"""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LEAN = ROOT / "lean"
MODULES = """
Slow Injective Pump PumpCases Growth GrowthCases Regular RegularCases
Prefix Sweep Divergence Remainder
""".split()
GENERATORS = {"pump": "Pump", "strict_growth": "Growth", "regular_growth": "Regular"}


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def generate():
    for file, family in GENERATORS.items():
        data = subprocess.check_output([sys.executable, "-B", HERE / (file + ".py"), "--lean"],
                                       cwd=ROOT, text=True)
        lean = LEAN / f"SmallMachine{family}Cases.lean"
        require(data == lean.read_text(), f"Generated file differs from {lean.name}")
        print(f"Regenerated {lean.name}", flush=True)


def verify(path):
    env = dict(os.environ, LEAN_PATH=str(path))
    for item in MODULES:
        name = "SmallMachine" + item
        print(f"Checking {name}", flush=True)
        subprocess.run(["lean", "-o", path / (name + ".olean"), name + ".lean"],
                       env=env, cwd=LEAN, check=True)
    query = """import SmallMachineRemainder
open SmallMachineDivergence
#print axioms census
#print axioms escape
#print axioms handoff
#print axioms SmallMachineRemainder.equivalent
#print axioms SmallMachineRemainder.width_floor
#eval toString [certified, assigned, remaining,
  SmallMachinePump.witnesses.map Prod.fst,
  SmallMachineGrowth.witnesses.map SmallMachineGrowth.Certificate.c,
  SmallMachineRegular.witnesses.map Prod.fst, direct]
"""
    result = subprocess.check_output(["lean", "--stdin"], input=query, env=env,
                                     cwd=ROOT, text=True)
    reports, output = result.strip().rsplit("\n", 1)
    print(reports)
    allowed = {"propext", "Quot.sound", "Classical.choice"}
    require(len(reports.splitlines()) == 5, "Expected five axiom reports")
    for line in reports.splitlines():
        require("depends on axioms: [" in line and
                set(line.split("[")[1].rstrip("]").split(", ")) <= allowed, line)
    return json.loads(json.loads(output))


def compare(certified, assigned, remaining, pump, growth, regular, direct):
    flagged = [int(line.split()[1].split("=")[1]) for line in
               (HERE / "z3.txt").read_text().splitlines() if line.startswith("OPEN-")]
    d3 = (HERE / "d3.txt").read_text().splitlines()
    g3 = (HERE / "g3.txt").read_text().splitlines()
    require([int(line.split()[0]) for line in d3] == flagged, "d3 rows differ from z3")
    require([int(line.split()[0]) for line in g3] ==
            [int(line.split()[0]) for line in d3 if line.endswith(" None")],
            "g3 rows differ from d3 remainder")
    require(assigned == [int(line.split()[0]) for line in g3 if line.endswith(" None")],
            "g3 open rows differ from the assignment at 1ee9749")
    require(sorted(certified + remaining) == flagged, "Unmatched or duplicate table code")
    require(pump + growth + regular + direct == certified, "Unexpected certificate grouping")
    for name, codes in (("Pump", pump), ("Growth", growth), ("Regular", regular),
                        ("Direct", direct)):
        added = len(set(codes) & set(assigned))
        print(f"{name}  {len(codes) - added} prior + {added} new = {len(codes)}")
    print(f"{len(certified)} of {len(flagged)} flagged tables have Lean escape proofs.")
    print(f"{len(set(assigned) & set(certified))} of the {len(assigned)} assigned tables are new.")
    print("Unresolved", *remaining)


if __name__ == "__main__":
    generate()
    with tempfile.TemporaryDirectory() as build:
        compare(*verify(Path(build)))
