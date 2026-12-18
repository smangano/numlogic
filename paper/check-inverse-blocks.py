"""Clean Lean build and optional reproduction of the inverse-block experiments."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent
LEAN = ROOT / "lean"
PAPER = ROOT / "paper"
BASE = ["CollatzDescent", "CollatzRunDescent", "CollatzDensityWindows"]
NEW = ["CollatzSuffixBridge", "CollatzInverseClock", "CollatzBlockMix",
       "CollatzClockStrip", "CollatzBlockAnchors"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check_lean(tmp):
    env = dict(os.environ, LEAN_PATH=str(tmp))
    shutil.copyfile(ROOT / "lean-toolchain", tmp / "lean-toolchain")
    declarations = []
    for mod in BASE + NEW:
        path = tmp / (mod + ".lean")
        shutil.copyfile(LEAN / path.name, path)
        subprocess.run(["lean", "-DwarningAsError=true", "-o", mod + ".olean", path.name],
                       cwd=tmp, env=env, check=True)
        if mod in NEW:
            declarations += [mod+"."+s for s in re.findall(r"^theorem (\w+)", path.read_text(), re.M)]
    if len(declarations) != 33:
        raise RuntimeError("Expected 33 theorem declarations in the five inverse-block files")
    (tmp / "Audit.lean").write_text("".join(f"import {mod}\n" for mod in NEW)
                                   + "".join(f"#print axioms {d}\n" for d in declarations))
    report = subprocess.check_output(["lean", "Audit.lean"], cwd=tmp, env=env, text=True)
    print(report, end="")
    lines = report.splitlines()
    if len(lines) != len(declarations):
        raise RuntimeError("Unexpected Lean diagnostics")
    for d, line in zip(declarations, lines):
        if line == f"'{d}' does not depend on any axioms":
            continue
        match = re.fullmatch(re.escape(f"'{d}' depends on axioms: ") + r"\[(.*)\]", line)
        if not match or set(match[1].split(", ")) - ALLOWED:
            raise RuntimeError("Unexpected axiom output: " + line)
    print(f"{len(BASE + NEW)} Lean modules rebuilt, {len(declarations)} public theorems checked.", flush=True)


def compare(cmd, file):
    if subprocess.check_output(cmd, text=True) != (PAPER / file).read_text():
        raise RuntimeError("Output differs from " + file)
    print("Reproduced " + file, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--experiments", action="store_true", help="rerun both CSV checks")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="inverse-blocks-") as folder:
        tmp = Path(folder)
        check_lean(tmp)
        if args.experiments:
            exe = tmp / "census"
            subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O3",
                            PAPER / "inverse-blocks.cpp", "-o", exe], check=True)
            compare([exe], "inverse-blocks.csv")
            compare([sys.executable, "-B", PAPER / "sample-block-anchors.py"],
                    "sample-block-anchors.csv")
