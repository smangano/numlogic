"""Build the preflight manifest from a clean checkout and isolated controls."""
import json
import platform
import subprocess
import sys
from pathlib import Path

from diagnostic import BUDGET, HERE, LIMIT, RESERVE, SEEDS, digest, dump
import syntax


def command(*args):
    return subprocess.check_output(args, cwd=HERE, text=True).strip()


def main():
    if command("git", "status", "--porcelain", "--untracked-files=no", "--", "."):
        raise ValueError("tracked implementation changed")
    sources = ["FREEZE.md", "RUN.md", "population.py", "tables.json",
               "custodian.py", "diagnostic.py", "proof.py", "probes.py",
               "syntax.py", "calibrate.py", "seals.json", "freeze_run.py",
               "../../oel/counts.py", "../../oel/scanner.py",
               "../../../orbit-lab/orbitlab/proof_data.py", "../../../orbit-lab/orbitlab/scan.py"]
    revision = command("git", "rev-parse", "HEAD")
    subprocess.run([sys.executable, "-B", "-m", "unittest", "discover",
                    "-p", "test_*.py"], check=True, cwd=HERE)
    path = HERE / "calibration.json"
    subprocess.run([sys.executable, "-B", "calibrate.py", str(path)], check=True, cwd=HERE)
    controls = json.loads(path.read_bytes())
    forecast = controls["forecast"]
    if forecast["census"] != syntax.census(len(json.loads((HERE / "tables.json").read_bytes()))):
        raise ValueError("control counts use the wrong table count")
    if forecast["last_level"] != [21, 21] or forecast["cumulative"][-1] != 5050950:
        raise ValueError("review forecast before launch")
    dump(HERE / "manifest.json", dict(
        version="D1", implementation=revision, base="91fff8d", grammar="36a1150",
        files={name: digest(HERE / name) for name in sources + ["calibration.json"]},
        seeds=SEEDS, seals=json.loads((HERE / "seals.json").read_bytes()),
        environment=dict(python=platform.python_version(), system=platform.system(),
                         release=platform.release(), machine=platform.machine(),
                         implementation=platform.python_implementation()),
        budget=BUDGET, closing_seconds=RESERVE, state_limit=LIMIT,
        controls_passed=True, forecast_levels=forecast["last_level"],
        rules="RUN.md", cap=syntax.CAP, counts="calibration.json#/forecast/census",
        replay='python3 -B diagnostic.py "$PRIVATE/run" "$PRIVATE"'))


if __name__ == "__main__":
    main()
