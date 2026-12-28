"""Replay the unrelated controls in fresh directories, with an explicit file list."""

import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
LAB = HERE.parents[1]
MODULES = ("SmallMachineSlow", "SmallMachineRegular", "OELCoverage",
           "OELCoverageIndex", "OELGrouping", "OELGroupingMoves")
PYTHON = ("__init__", "scanner", "products", "coverage", "grouping_reader",
          "grouping_product", "grouping_graph", "grouping_policy",
          "grouping_validation", "grouping_replay")
TESTS = ("reader", "product", "graph", "policy")


def export(root):
    (root / "oel").mkdir(parents=True)
    (root / "tests").mkdir()
    for name in PYTHON:
        shutil.copy(LAB / "oel" / f"{name}.py", root / "oel")
    for name in TESTS:
        shutil.copy(LAB / "tests" / f"test_grouping_{name}.py", root / "tests")
    shutil.copy(LAB.parent / "lean-toolchain", root)
    for name in MODULES:
        shutil.copy(LAB.parent / "lean" / f"{name}.lean", root)


def run(root, seed):
    env = dict(os.environ, PYTHONPATH="", PYTHONHASHSEED=str(seed), LEAN_PATH=str(root))

    def checked(*args, capture=False):
        p = subprocess.run(args, cwd=root, env=env, check=True, timeout=120,
                           stdout=subprocess.PIPE if capture else None)
        return p.stdout

    py = (sys.executable, "-B", "-S", "-m")
    checked(*py, "unittest", "discover", "-s", "tests")
    cmd = (*py, "oel.grouping_validation")
    report = checked(*cmd, capture=True)
    if report != (HERE / "validation.json").read_bytes():
        raise ValueError("arithmetic validation report changed")
    proofs = checked(*cmd, "--lean", capture=True)
    return proofs, checked


def main():
    with tempfile.TemporaryDirectory() as tmp:
        first, second = Path(tmp) / "first", Path(tmp) / "second"
        export(first)
        proofs, checked = run(first, 13)
        # Different process, file tree and hash seed. The decoy is outside
        # the second export and contains only a deliberately invalid marker.
        (Path(tmp) / "decoy.json").write_text("must never be read")
        export(second)
        replay, _ = run(second, 47)
        if proofs != replay:
            raise ValueError("control submissions changed between exports")
        print("Identical submissions, SHA-256", hashlib.sha256(proofs).hexdigest(), flush=True)
        (first / "Validation.lean").write_bytes(proofs)
        for name in (*MODULES, "Validation"):
            checked("lean", "-DwarningAsError=true", "-o", name + ".olean", name + ".lean")
        # Some elan distributions install no separate leanchecker shim.
        lean_bin = Path(checked("lean", "--print-prefix", capture=True).decode().strip()) / "bin"
        for name in (*MODULES[3:], "Validation"):
            checked(str(lean_bin / "leanchecker"), "-v", name)


if __name__ == "__main__":
    main()
