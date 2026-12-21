"""Rebuild the 315 classification, absorption and ranking proofs and audit their theorems.

Run python3 -B experiments/SmallMachine315Audit.py with the repository's Lean toolchain.
Only Lean sources and the toolchain pin are copied into the temporary build.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
TARGET = "SmallMachine315Obstruction"
REQUIRED = {
    "rank_step", "rank_le", "arithmetic", "periodic_iff", "fixed_iff",
    "period_two_iff", "cycle_at_length", "swap", "bounds", "visits_le",
    "eventually_off_four", "Periodic.project_run", "return_iff", "recurrence_classification",
    "Z_succ", "frames_twelve", "frames_parity", "frames_bounds", "absorption",
    "absorption_iter", "absorption_width", "empty_core_periodic", "first_entry",
    "Z_cut", "Z_width", "mask_cut", "sync", "within_iff", "count_obstruction",
    "mask_obstruction", "scanner_obstruction",
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def audit(out):
    shutil.copyfile(ROOT / "lean-toolchain", out / "lean-toolchain")
    env = dict(os.environ, LEAN_PATH=str(out), LEAN_SRC_PATH=str(LEAN))

    def lean(*args, source=None):
        result = subprocess.run(
            ["lean", "-DwarningAsError=true", *args], env=env, cwd=out, input=source,
            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.returncode:
            raise SystemExit(result.stdout or f"Lean failed on {args}")
        return result.stdout

    built = set()

    def build(src):
        if src in built:
            return
        shutil.copyfile(src, out / src.name)
        for line in lean("--src-deps", src.name).splitlines():
            dep = Path(line)
            if dep.parent == LEAN:
                build(dep)
        print("Checking", src.name, flush=True)
        lean("-o", src.stem + ".olean", src.name)
        built.add(src)

    build(LEAN / (TARGET + ".lean"))
    checker = Path(lean("--print-prefix").strip()) / "bin" / "leanchecker"
    subprocess.run([checker, "-v", *sorted(src.stem for src in built)],
                   cwd=out, env=env, check=True)
    # Ask Lean for the theorem inventory so newly added theorems are covered.
    header = f"import {TARGET}\n"
    inventory = lean("--stdin", source=header + """
import Lean.CoreM
open Lean
#eval show CoreM Unit from do
  for (n, info) in (← getEnv).constants do
    if let .thmInfo _ := info then
      if (`SmallMachine315).isPrefixOf n && !n.isInternal then IO.println n
""")
    names = sorted(inventory.splitlines())
    missing = {f"SmallMachine315.{n}" for n in REQUIRED} - set(names)
    if missing:
        raise SystemExit(f"Missing required theorems: {sorted(missing)}")

    query = "".join(f"#print axioms {n}\n" for n in names)
    report = lean("--stdin", source=header + query)
    lines = report.splitlines()
    if len(lines) != len(names):
        raise SystemExit("Unexpected axiom report:\n" + report)
    for name, line in zip(names, lines):
        if line == f"'{name}' does not depend on any axioms":
            continue
        prefix = f"'{name}' depends on axioms: ["
        if not (line.startswith(prefix) and line.endswith("]") and
                set(line[len(prefix):-1].split(", ")) <= ALLOWED):
            raise SystemExit("Unexpected axiom report: " + line)
    print(report, end="")
    print(f"Replayed {len(built)} modules and audited {len(names)} theorem declarations "
          "in SmallMachine315, including generated equations.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="machine315-") as tmp:
        audit(Path(tmp))
