"""Rebuild the 40554 and 315 proofs and their combined three-state census.

Run python3 -B experiments/SmallMachine40554Audit.py from the repository root.
The temporary build starts with only the Lean version pin and copies sources
as needed. The final Python comparison is a diagnostic, separate from replay.
"""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
MODULES = ("SmallMachine40554", "SmallMachine40554Entry", "SmallMachine40554Return",
           "SmallMachine40554Cycles", "SmallMachine315Price", "SmallMachineReturnCensus")
REQUIRED = {
    "SmallMachine40554": "marker transfer enter normalize six singleton exit_zero exit_two "
                          "exit_four jump word_bound visits cycles",
    "SmallMachine315Price": "nonincrease run_bound cycles",
    "SmallMachineReturnCensus": "reaches315 cycles28706 census_update all_removed",
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def tick(code, x):
    """Decode the six base-six digits, read low first, flush twice and drop one bit."""
    state = raw = 0
    for i in range(x.bit_length() + 2):
        b = (x >> i) & 1
        row = code // 6**(2 * state + b) % 6
        state, emitted = divmod(row, 2)
        raw |= emitted << i
    return raw >> 1


def compare(lean, header):
    data = lean("--stdin", source=header + """
open SmallMachineSlow SmallMachineRegular
def sample (x : Nat) : List Nat :=
  [tick 40554 x, tick 13820 (2*x+1), run 40554 x (width x), run 315 x 2]
#eval toString ((List.range 1024).map sample)
#eval toString SmallMachineReturnCensus.remaining
#eval toString SmallMachineReturnCensus.remainingTargets
""")
    rows, remaining, targets = [json.loads(json.loads(s)) for s in data.splitlines()]
    if len(rows) != 1024 or (len(remaining), len(targets)) != (14, 12):
        raise SystemExit("Unexpected sample count or census")
    for x, row in enumerate(rows):
        y = x
        for _ in range(x.bit_length()):
            y = tick(40554, y)
        expected = [tick(40554, x), tick(13820, 2*x+1), y, tick(315, tick(315, x))]
        if row != expected:
            raise SystemExit(f"Decoder mismatch at {x}: {row} != {expected}")
    print(f"{len(rows)} inputs agree on the 40554 tick, 13820 marker, "
          "40554 entry word and two ticks of 315.")
    print(len(remaining), "open tables represented by", len(targets), "machines:", targets)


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

    for module in MODULES:
        build(LEAN / (module + ".lean"))
    checker = Path(lean("--print-prefix").strip()) / "bin" / "leanchecker"
    subprocess.run([checker, "-v", *MODULES], cwd=out, env=env, check=True)

    # Discover public theorems in the three namespaces, including equations.
    header = "".join(f"import {m}\n" for m in MODULES)
    prefixes = ", ".join("`" + ns for ns in REQUIRED)
    inventory = lean("--stdin", source=header + f"""
import Lean.CoreM
open Lean
#eval show CoreM Unit from do
  for (n, info) in (← getEnv).constants do
    if let .thmInfo _ := info then
      if !n.isInternal && [{prefixes}].any (·.isPrefixOf n) then IO.println n
""")
    names = sorted(inventory.splitlines())
    missing = {f"{ns}.{n}" for ns, group in REQUIRED.items() for n in group.split()} - set(names)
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
    print(f"Rebuilt {len(built)} modules, replayed {len(MODULES)} and checked axioms "
          f"for {len(names)} public theorem declarations.")
    compare(lean, header)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="machine40554-") as tmp:
        audit(Path(tmp))
