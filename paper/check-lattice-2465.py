"""Clean build, exhaustive evaluations and axiom audit for lattice cycles.

Run from any directory with Python 3.10+ and the pinned Lean toolchain.
The only input to the exhaustive evaluation is the Lean source.
"""
import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
COMMON = ["Lattice2465" + s for s in (
    "Base", "Integer", "Repeat", "Phase", "Search", "Masks", "Sound"
)]
EXCLUSION = ["Lattice2465Eval", "Lattice2465", "Lattice2465Checks"]
CLASSIFICATION = ["Lattice" + s for s in (
    "PeriodBase", "Orbit", "Catalog", "Supports", "Canonical", "Reach", "Periods",
    "Negative", "Signed", "Multiplicity", "Counts", "CatalogEval", "Classification",
    "MoreCounts", "NegativeSearch", "ExtraCatalog", "ExtraCounts", "ClassChecks",
)]


def audit(report, classification):
    standard = {"propext", "Classical.choice", "Quot.sound"}
    evaluation = {"exhaustive._native.native_decide.ax_1_1"}
    catalog = {"classExhaustive._native.native_decide.ax_1_1"}
    nineteen = {"extraNineteen._native.native_decide.ax_1_1"}
    expected = {
        "listedNonneg": standard,
        "classification_of_sweep": standard,
        "formulas_of_sweep": standard,
        "classExhaustive": {"propext"} | catalog,
        "period_classification": standard | catalog,
        "period_gap": standard | catalog,
        "signed_counts": standard | catalog,
        "smallNegativeOfBound": standard,
        "NegativeSearch.complete": standard,
        "extra_of_checks": standard,
        "counts_one": standard,
        "counts_three_of_sweep": standard,
        "counts_eleven_of_sweep": standard,
        "counts_nineteen_of_checks": standard,
        "extraNineteen": nineteen,
        "counts_three": standard | catalog,
        "counts_eleven": standard | catalog,
        "counts_nineteen": standard | catalog | nineteen,
        "additional_signed_counts": standard | catalog | nineteen,
    } if classification else {
        "exclusion_of_sweep": standard,
        "exhaustive": {"propext"} | evaluation,
        "no_24_65": standard | evaluation,
    }
    for theorem, allowed in expected.items():
        pattern = rf"'Lattice2465\.{re.escape(theorem)}' depends on axioms:\s*\[([^\]]*)\]"
        found = re.findall(pattern, report)
        if len(found) != 1 or {a.strip() for a in found[0].split(",")} != allowed:
            raise RuntimeError(f"Unexpected axiom report for {theorem}: {found}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=8, help="Lean worker threads")
    parser.add_argument("--only", choices=["exclusion", "classification"],
                        help="build just one of the two independent evaluations")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=LEAN, text=True).strip()
    modules = COMMON.copy()
    if args.only != "classification":
        modules.extend(EXCLUSION)
    if args.only != "exclusion":
        modules.extend(CLASSIFICATION)
    with tempfile.TemporaryDirectory(prefix="lattice-2465-") as out:
        env = dict(os.environ, LEAN_PATH=out)
        for name in modules:
            print(f"Checking {name}", flush=True)
            cmd = ["lean", f"-j{args.jobs}", "-s65536", "-DwarningAsError=true",
                   "-o", str(Path(out) / f"{name}.olean"), f"{name}.lean"]
            result = subprocess.run(cmd, cwd=LEAN, env=env, text=True,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if result.stdout:
                print(result.stdout, end="", flush=True)
            result.check_returncode()
            if name in ("Lattice2465Checks", "LatticeClassChecks"):
                audit(result.stdout, name == "LatticeClassChecks")
        # Replay declarations from the new object files. Like the kernel,
        # leanchecker accepts the native decision axiom. The clean build above
        # actually ran the computation that produced it.
        checker = Path(prefix) / "bin" / "leanchecker"
        subprocess.run([checker, "-v", *modules], cwd=LEAN, env=env, check=True)
    print("All selected checks passed with exactly the expected axioms for each theorem.")


if __name__ == "__main__":
    main()
