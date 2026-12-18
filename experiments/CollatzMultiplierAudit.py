"""Build the classification and its 3-to-5 specialization in an empty directory."""

from pathlib import Path
import os
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
MODULES = """
CollatzRecodingMath CollatzMultiplierCore CollatzMultiplierWitness
CollatzMultiplierBound CollatzMultiplierMachine CollatzMultiplierRun
CollatzMultiplierScale CollatzMultiplierClock CollatzMultiplierExists
CollatzMultiplierTrie CollatzMultiplierClassification
CollatzDescent CollatzRunDescent CollatzDigitEnvelope CollatzRecodingWitness
CollatzRecodingLift CollatzRecodingCost CollatzRecodingExists
""".split()

RESULTS = """
witness translation_obstruction lower_at lower Machine.iso Machine.split_run
Machine.run_then Machine.undo_run Machine.run_undo scale same_multiplier
exists_normal unique_normal realize_bounded at_width_normal at_width cost_at signed_cost classification bounded_designs
BooleanMachine.recoding_bits BooleanMachine.recoding_exists
BooleanMachine.recoding_unique
""".split()


def main():
    with tempfile.TemporaryDirectory(prefix="numlogic-multipliers-") as out:
        env = dict(os.environ, LEAN_PATH=out)

        def lean(*args):
            return subprocess.run(["lean", *args], env=env, cwd=LEAN, text=True,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT)

        for module in MODULES:
            built = lean("-o", Path(out) / (module + ".olean"), module + ".lean")
            if built.returncode or built.stdout.strip():
                raise SystemExit(built.stdout or f"Build failed for {module}")
        check = Path(out) / "Check.lean"
        check.write_text("import CollatzMultiplierClassification\n"
                         "import CollatzMultiplierExists\n"
                         "import CollatzRecodingExists\nopen CollatzMultiplier\n"
                         + "".join(f"#print axioms {name}\n" for name in RESULTS))
        report = lean(check)
        print(report.stdout, end="")
        if report.returncode:
            raise SystemExit(report.returncode)
        lines = report.stdout.splitlines()
        if len(lines) != len(RESULTS):
            raise SystemExit("Unexpected number of audit lines")
        allowed = {"propext", "Classical.choice", "Quot.sound"}
        for name, line in zip(RESULTS, lines):
            decl = name if name.startswith("BooleanMachine.") else "CollatzMultiplier." + name
            marker = f"'{decl}' depends on axioms: ["
            if line == f"'{decl}' does not depend on any axioms":
                continue
            if not line.startswith(marker) or not line.endswith("]"):
                raise SystemExit("Unexpected audit output for " + decl)
            if set(line[len(marker):-1].split(", ")) - allowed:
                raise SystemExit("Unexpected axiom in " + decl)
        print(f"Verified {len(MODULES)} modules and {len(RESULTS)} declarations.")


if __name__ == "__main__":
    main()
