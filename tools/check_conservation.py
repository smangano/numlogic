"""Build Claude's S1 and S2 against a local Mathlib checkout and replay them.

Usage and cache setup are in notes/scanner-conservation.md.
"""

import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
NAME = "SmallMachineConservation"
MODULES = [NAME + s for s in ("Average", "Reader", "Mean", "Graph", "Product", "Cycles", "")]
THEOREMS = [
    "avg_pad", "Scanner.avg_tick", "S1", "Graph.nonneg_cycle", "Graph.conserve",
    "Graph.potential_path", "root_mean", "prefix_bound", "S2_nonneg", "S2_edges",
    "S2", "S2_rising", "ofCode_tick", "target_rows", "target_flush", "S1_seven", "S2_seven",
]
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def audit(env):
    names = [f"{NAME}.{t}" for t in THEOREMS]
    source = f"import {NAME}\n" + "".join(f"#print axioms {t}\n" for t in names)
    result = subprocess.run(["lean", "--stdin"], cwd=ROOT, env=env, input=source,
                            text=True, stdout=subprocess.PIPE)
    print(result.stdout, end="")
    result.check_returncode()
    for t in names:
        prefix = re.escape(f"'{t}'")
        if re.search(prefix + r" does not depend on any axioms", result.stdout):
            continue
        match = re.search(prefix + r" depends on axioms:\s*\[([^\]]*)\]", result.stdout)
        if match is None or not set(re.split(r",\s*", match[1])) <= STANDARD:
            raise SystemExit(f"Unexpected or missing axiom report for {t}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mathlib", type=Path, help="Mathlib checkout with the v4.29.0 cache")
    args = parser.parse_args()
    mathlib = args.mathlib.resolve()
    toolchain = (ROOT / "lean-toolchain").read_text().strip()
    if (mathlib / "lean-toolchain").read_text().strip() != toolchain:
        parser.error(f"Mathlib must use {toolchain}")
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    subprocess.run(["lake", "build", "--wfail", "SmallMachine14247Census"],
                   cwd=ROOT, env=env, check=True)
    paths = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                    cwd=mathlib, env=env, text=True).strip()
    with tempfile.TemporaryDirectory(prefix="scanner-conservation-") as build:
        env["LEAN_PATH"] = os.pathsep.join([build, str(ROOT / ".lake/build/lib/lean"), paths])
        for module in MODULES:
            print(f"Checking {module}", flush=True)
            subprocess.run(["lean", "-DwarningAsError=true", "-R", "mathlib",
                            "-o", f"{build}/{module}.olean", f"mathlib/{module}.lean"],
                           cwd=ROOT, env=env, check=True)
        subprocess.run(["leanchecker", "-v", *MODULES], cwd=ROOT, env=env, check=True)
        audit(env)


if __name__ == "__main__":
    main()
