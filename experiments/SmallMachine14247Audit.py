"""Clean Lean build, kernel replay and axiom checks for the 14247 deadline."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "claude" / "machines"))
from audit_families import LEAN, inspect_modules


MODULES = ("Slow", "Pump", "Growth", "Regular", "Bound", "14247", "14247Deadline",
           "14247Boundary", "14247Suffix", "14247Combined", "14247Images", "14247Finite",
           "14247Split", "14247Oscillator", "14247Growth", "14247Window", "14247Cover",
           "14247Stacks", "14247Contraction", "14247Termination")
CHECKS = {
    "14247": (
        "OnCycle.tick_mem OnCycle.six OnCycle.later onCycle_mono deadline_iff "
        "Deadline.cycles Deadline.lower witness22616 Deadline.three_le "
        "start_succ last_state at_cut deadline_iff_boundary deadline_of_invariant "
        "extend_length extend_cons start_length start_mod start_cons drop_start "
        "reachable_start Reachable.suffix Reachable.extend_bit Reachable.suffixOK SuffixOK.step "
        "Combined.pooled Combined.admitted Combined.fails_nine Combined.unreachable "
        "Combined.trajectory Combined.first_hit Combined.insufficient "
        "Tree.left Tree.right Tree.scan_mem Tree.drop_mem Tree.after_mem Tree.full_mem "
        "Tree.test_sound Tree.check_sound deadline22 optimal22 deadline24 optimal24 "
        "Split.sources Split.trajectory Split.first_hit Split.unreachable Split.insufficient "
        "Split.mixed_stack Split.independent_lists "
        "Window.width_bound shrink21 tight21 shorter shrink22 entry_by_width entry_bound22 "
        "windowTime_linear entry_bound cycles periodic_iff least_period_iff"
    ),
}


def audit(out):
    env = dict(os.environ, LEAN_PATH=str(out))
    names = ["SmallMachine" + suffix for suffix in MODULES]
    for name in names:
        print("Building", name, flush=True)
        subprocess.run(["lean", "-DwarningAsError=true", "-o", out / (name + ".olean"),
                        name + ".lean"], cwd=LEAN, env=env, check=True)
    root = subprocess.check_output(["lean", "--print-prefix"], cwd=LEAN, text=True)
    checker = Path(root.strip()) / "bin" / "leanchecker"
    # leanchecker resolves its standard library using the cwd's toolchain pin.
    subprocess.run([checker, "-v", *names], env=env, cwd=LEAN, check=True)
    inspect_modules(out, MODULES, CHECKS, "")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="machine14247-") as directory:
        audit(Path(directory))
