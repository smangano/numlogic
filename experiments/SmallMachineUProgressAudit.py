"""Rebuild the U certificate results from source and check the kernel axioms.

No compiled files from the working tree, no SmallMachineUConvergence module.
Run python3 -B experiments/SmallMachineUProgressAudit.py with Lean 4.29.0.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
MODULES = """
SmallMachineSlow SmallMachinePump SmallMachineToy SmallMachineToyMinimal
SmallMachineFive SmallMachineFiveArithmetic SmallMachineRegular SmallMachineU
SmallMachineUCell SmallMachineUFront SmallMachineUSparse SmallMachineUMersenne
CollatzRecodingMath SmallMachineUTrace SmallMachineUAlarm
SmallMachineUEnvelopeLower SmallMachineUEnvelope SmallMachineUEnvelopeRun
SmallMachineUPeriodic SmallMachineUFromEnvelope SmallMachineUCounter
SmallMachineUProgress SmallMachineUEnvelopeNFA
""".split()

THEOREMS = """
trace_iff trace_representative trace_realize_small Monitor.short_path
Monitor.excess_cost Monitor.mersenne_cost Monitor.defeat_advice Monitor.promised_cost
EnvelopeLower.fiber_bound EnvelopeLower.width_limit EnvelopeLower.delayed_cost
EnvelopeLower.sampled_cost EnvelopeLower.impossible
EnvelopeLower.NFA.subset_iff EnvelopeLower.NFA.impossible
Envelope.eleven_controls Envelope.machine_iff
Envelope.cover_all Envelope.cover_step Envelope.cover_lt
Envelope.separation Envelope.mersenne_name Sparse.periodic_one
repetition_hits_one Certifies.terminates from_envelope
counter_iff counter_complete cap_sound cap_iff_excess recognition_cost
budget_iff finite_iff exact_width_cost separation
""".split()

EXAMPLES = """
open SmallMachineU SmallMachineRegular
example : width 31 = 5 := by decide +kernel
example : width (orbit 31 5) = 10 := by decide +kernel
example : (trace 31 16).foldl counterStep (some 0) = some 0 := by decide +kernel
example : (trace 31 17).foldl counterStep (some 0) = none := by decide +kernel
example : (trace 31 20).foldl (capStep 5) (capStart 5) = capRing 5 := by decide +kernel
example : (trace 31 20).foldl (capStep 4) (capStart 4) = capDead 4 := by decide +kernel
"""


def main():
    with tempfile.TemporaryDirectory(prefix="u-progress-") as tmp:
        out = Path(tmp)
        shutil.copyfile(ROOT / "lean-toolchain", out / "lean-toolchain")

        def lean(*args):
            run = subprocess.run(["lean", *args], cwd=out, text=True,
                                 env=dict(os.environ, LEAN_PATH=tmp),
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if run.returncode:
                raise SystemExit(run.stdout or f"Lean failed with {args}")
            return run.stdout

        for name in MODULES:
            source = name + ".lean"
            shutil.copyfile(LEAN / source, out / source)
            messages = lean("-o", name + ".olean", source)
            if messages.strip():
                raise SystemExit(messages)
        (out / "Audit.lean").write_text(
            "import SmallMachineUProgress\nimport SmallMachineUEnvelopeNFA\n" + EXAMPLES +
            "".join(f"#print axioms SmallMachineU.{name}\n" for name in THEOREMS))
        report = lean("Audit.lean")
        print(report, end="")
        lines = report.splitlines()
        if len(lines) != len(THEOREMS):
            raise SystemExit("Unexpected Lean diagnostics or missing audit lines")
        for name, line in zip(THEOREMS, lines):
            decl = f"'SmallMachineU.{name}'"
            if line == decl + " does not depend on any axioms":
                continue
            prefix = decl + " depends on axioms: ["
            if not line.startswith(prefix) or not line.endswith("]"):
                raise SystemExit("Unexpected axiom report for " + decl)
            if set(line[len(prefix):-1].split(", ")) - {"propext", "Classical.choice", "Quot.sound"}:
                raise SystemExit("Unexpected axiom in " + decl)
        print(f"Verified {len(MODULES)} modules, {len(THEOREMS)} declarations "
              f"and {EXAMPLES.count('example :')} examples.")


if __name__ == "__main__":
    main()
