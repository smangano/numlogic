"""Clean build, exhaustive evaluations and axiom audit for lattice cycles.

Run from any directory with Python 3.10+ and the pinned Lean toolchain.
The only input to the exhaustive evaluation is the Lean source.
"""
import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
COMMON = ["Lattice2465" + s for s in (
    "Base", "Integer", "Repeat", "Phase", "Search", "Masks", "Sound"
)]
EXCLUSION = ["Lattice2465Eval", "Lattice2465", "Lattice2465Checks"]
CLASSIFICATION = ["Lattice" + s for s in (
    "PeriodBase", "Reduced", "Orbit", "Catalog", "Supports", "Canonical", "Reach", "Periods",
    "Negative", "Signed", "Multiplicity", "Counts", "CatalogEval", "Classification",
    "MoreCounts", "NegativeSearch", "ExtraCatalog", "ExtraCounts",
    "LongActive", "LongActiveEval", "ClassChecks", "LongHeight", "LongCuts",
    "Replay", "ReplayRows", "ReplayWitness", "ReplaySound", "ReplayTargets",
    "ReplayQueue", "ReplayChecks",
)]

# Executable dependencies only. Build from the same clean source and
# toolchain as the proof. No C or C++ search program is linked.
NATIVE = {"Lattice" + s for s in (
    "2465Base", "2465Integer", "PeriodBase", "Reduced", "Replay", "ReplayQueue",
)}


def compile_replay(prefix, out):
    compiler = Path(prefix) / "bin" / "leanc"
    objects = []
    for module in sorted(NATIVE):
        obj = out / (module + ".o")
        subprocess.run([compiler, "-fPIC", "-DLEAN_EXPORTING", "-O3", "-c",
                        out / (module + ".c"), "-o", obj], cwd=LEAN, check=True)
        objects.append(obj)
    plugin = out / "libLatticeReplayQueue.so"
    subprocess.run([compiler, "-shared", "-Wl,--no-gc-sections", "-o", plugin,
                    *objects], cwd=LEAN, check=True)
    return plugin


def audit(report, module):
    standard = {"propext", "Classical.choice", "Quot.sound"}
    evaluation = {"exhaustive._native.native_decide.ax_1_1"}
    catalog = {"classExhaustive._native.native_decide.ax_1_1"}
    nineteen = {"extraNineteen._native.native_decide.ax_1_1"}
    long_box = {"longActiveVerified._native.native_decide.ax_1_1"}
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
        "active84_of_checks": standard,
        "active103_of_checks": standard,
        "longActiveVerified": long_box,
        "active84": standard | catalog | long_box,
        "active103": standard | catalog | long_box,
    } if module == "LatticeClassChecks" else {
        "exclusion_of_sweep": standard,
        "exhaustive": {"propext"} | evaluation,
        "no_24_65": standard | evaluation,
    }
    if module == "LatticeReplayChecks":
        expected = {
            "longHeight": standard,
            "longOdd": {"propext", "Quot.sound"},
            "longStart": {"propext", "Quot.sound"},
            "Replay.counts": standard,
            "Replay.queued_eq": {"propext", "Quot.sound"},
            "Replay.certify11": standard | catalog,
            "Replay.certify19": standard | catalog,
            "Replay.certify84": standard | catalog | long_box,
            "Replay.certify103": standard | catalog | long_box,
        }
        for period in (11, 19):
            name = f"short{period}"
            expected[f"Replay.{name}"] = {
                "propext", "Quot.sound", f"{name}._native.native_decide.ax_1_1"
            }
    if module in ("LatticeReplay103", "LatticeReplay84"):
        period = module.removeprefix("LatticeReplay")
        replay = {"propext", "Quot.sound", f"exhaustive{period}._native.native_decide.ax_1_1"}
        expected = {
            f"Replay.exhaustive{period}": replay,
            f"Replay.counts{period}": standard | catalog | long_box | replay,
        }
    if module == "LatticeTable":
        expected = {
            "table_counts": standard | catalog | nineteen | long_box | {
                f"exhaustive{period}._native.native_decide.ax_1_1" for period in (84, 103)
            }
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
                        help="build just one of the two proof families")
    parser.add_argument("--long", choices=["103", "84", "both"],
                        help="also replay the selected full long-period certificates")
    parser.add_argument("--compile-replay", action="store_true",
                        help="Linux: compile Lean's replay functions for the controls and long runs")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if args.long and args.only == "exclusion":
        parser.error("--long requires the classification modules")
    if args.compile_replay and (not sys.platform.startswith("linux") or args.only == "exclusion"):
        parser.error("--compile-replay requires Linux and the classification modules")
    prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=LEAN, text=True).strip()
    modules = COMMON.copy()
    if args.only != "classification":
        modules.extend(EXCLUSION)
    if args.only != "exclusion":
        modules.extend(CLASSIFICATION)
    if args.long:
        for period in ("103", "84"):
            if args.long in (period, "both"):
                modules.append("LatticeReplay" + period)
        if args.long == "both":
            modules.append("LatticeTable")
    with tempfile.TemporaryDirectory(prefix="lattice-2465-") as out:
        env = dict(os.environ, LEAN_PATH=out)
        plugin = None
        for name in modules:
            print(f"Checking {name}", flush=True)
            cmd = ["lean", f"-j{args.jobs}", "-s65536", "-DwarningAsError=true",
                   "-DmaxHeartbeats=2000000",
                   "-o", str(Path(out) / f"{name}.olean"), f"{name}.lean"]
            if args.compile_replay and name in NATIVE:
                cmd[1:1] = ["-c", str(Path(out) / f"{name}.c")]
            if args.compile_replay and name in ("LatticeReplayChecks", "LatticeReplay103",
                                                "LatticeReplay84"):
                if plugin is None:
                    plugin = compile_replay(prefix, Path(out))
                cmd.insert(-1, f"--plugin={plugin}")
            result = subprocess.run(cmd, cwd=LEAN, env=env, text=True,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if result.stdout:
                print(result.stdout, end="", flush=True)
            result.check_returncode()
            if "PANIC" in result.stdout:
                raise RuntimeError(f"Lean reported a panic while checking {name}")
            if name.endswith("Checks") or name in ("LatticeReplay103", "LatticeReplay84",
                                                    "LatticeTable"):
                audit(result.stdout, name)
        # Replay declarations from the new object files. Like the kernel,
        # leanchecker accepts the native decision axiom. The clean build above
        # actually ran the computation that produced it.
        checker = Path(prefix) / "bin" / "leanchecker"
        subprocess.run([checker, "-v", *modules], cwd=LEAN, env=env, check=True)
    print("All selected checks passed with exactly the expected axioms for each theorem.")


if __name__ == "__main__":
    main()
