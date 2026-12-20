"""Rebuild the two-cycle proof and check the boundary of compiler trust.

Run python3 -B claude/machines/audit_17169_cycles.py at the repository root.
No solver, downloaded data, or pre-built Lean modules are required.
"""
import os
from pathlib import Path
import subprocess
import tempfile

import audit_17169 as weighted
import audit_families as families
from audit_families import require
import first_17169
import plateau_17169

MODULES = ("DFA Tight First Last Min Product Preimage Chain Cycles Time Eval Classification")
PURE = ("tight_sound first_sound last_sound last_realized Preimage.Witness.sound "
        "chain_sound plateau_of_check cycle_edges ten_can_fail time_score "
        "reaches_of_plateau periodic_iff_of_plateau fixed_iff_of_plateau "
        "period_five_iff_of_plateau").split()
COMPILED = ("layers_checked plateau plateau_iff reaches reaches_by_width periodic_iff "
            "fixed_iff period_five_iff recurrence_classification").split()
NATIVE = "SmallMachine17169.layers_checked._native.native_decide.ax_1_1"


def inspect(path):
    names = ["SmallMachine17169." + name for name in PURE + COMPILED]
    query = "import SmallMachine17169Classification\n"
    query += "".join(f"#print axioms {name}\n" for name in names)
    result = subprocess.run(["lean", "--stdin"], input=query, text=True, capture_output=True,
                            cwd=families.LEAN, env=dict(os.environ, LEAN_PATH=str(path)))
    require(result.returncode == 0, result.stdout + result.stderr)
    lines = result.stdout.replace(",\n ", ", ").splitlines()
    require(len(lines) == len(names), result.stdout)
    for i, (name, line) in enumerate(zip(names, lines)):
        prefix = f"'{name}' depends on axioms: ["
        require(line.startswith(prefix) and line.endswith("]"), line)
        extra = set(line[len(prefix):-1].split(", ")) - {"propext", "Quot.sound", "Classical.choice"}
        require(extra == (set() if i < len(PURE) else {NATIVE}), line)
    print(f"{len(PURE)} kernel-only results, {len(COMPILED)} with the single compiler check {NATIVE}.")


def main():
    for module in (weighted, first_17169):
        require(module.DATA.read_text(encoding="utf-8") == module.lean_certificate(),
                f"Certificate differs in {module.DATA}")
    plateau_17169.replay()
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory)
        extra = " ".join("17169" + name for name in MODULES.split())
        families.build(path, weighted.MODULES + " " + extra)
        families.inspect_modules(path, weighted.MODULES.split(), weighted.CHECKS, "")
        inspect(path)
    print("17169 has exactly the fixed point 0 and the five-cycle 15, 30, 27, 60, 54.")


if __name__ == "__main__":
    main()
