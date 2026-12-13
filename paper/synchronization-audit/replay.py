"""Rebuild the standard Collatz synchronization proof in a fresh temporary directory."""

import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


SNAPSHOT = "131bffa85f7409708215064b652bafc68b95fcdb"
RAW = f"https://raw.githubusercontent.com/the-omega-institute/trureturing/{SNAPSHOT}"
DYNAMICS = "D5.S3.Analytic.PetojevicTamura.Dynamics"
MODULES = [
    "CollatzInvariant", "UniformCoalescence", "OriginalBridge.Transitions",
    "OriginalBridge", "ResidueCorrespondence",
]


def main():
    build = Path(tempfile.mkdtemp(prefix="numlogic-synchronization-"))
    print(f"Replay directory: {build}", flush=True)

    def run(*args):
        subprocess.run(args, cwd=build, check=True)

    def fetch(name):
        path = build / name
        path.parent.mkdir(parents=True, exist_ok=True)
        run("curl", "-fsSL", "--retry", "3", "-o", path, f"{RAW}/{name}")
        return path

    fetch("lean-toolchain")
    manifest_path = fetch("lake-manifest.json")
    manifest = json.loads(manifest_path.read_text())
    # These five upstream modules import Mathlib. The full repository also
    # declares an unused local research library, omegamath.
    manifest["packages"] = [p for p in manifest["packages"] if p["name"] != "omegamath"]
    manifest["name"] = "Audit"
    manifest_path.write_text(json.dumps(manifest, indent=2) + "\n")
    mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
    (build / "lakefile.toml").write_text(
        'name = "Audit"\n[[require]]\nname = "mathlib"\n'
        f'git = "{mathlib["url"]}"\nrev = "{mathlib["inputRev"]}"\n'
        '[[lean_lib]]\nname = "D5"\n'
    )
    imports = set()
    for suffix in MODULES:
        name = f"{DYNAMICS}.{suffix}".replace(".", "/") + ".lean"
        source = fetch(name).read_text()
        imports.update(re.findall(r"^(?:public )?import (Mathlib\.[\w.]+)", source, re.M))

    shutil.copy(Path(__file__).with_name("SynchronizationAudit.lean"), build)
    run("lake", "exe", "cache", "get", *sorted(imports))
    for package in manifest["packages"]:
        checkout = build / ".lake/packages" / package["name"]
        actual = subprocess.check_output(["git", "-C", checkout, "rev-parse", "HEAD"], text=True)
        if actual.strip() != package["rev"]:
            raise ValueError(f"Wrong revision for {package['name']}")
    run("lake", "build", f"{DYNAMICS}.OriginalBridge", f"{DYNAMICS}.ResidueCorrespondence")
    run("lake", "env", "lean", "-o", ".lake/build/lib/lean/SynchronizationAudit.olean",
        "SynchronizationAudit.lean")
    run("lake", "env", "leanchecker", "--verbose", DYNAMICS, "SynchronizationAudit")
    run("lake", "env", "leanchecker", "--fresh", "--verbose", "SynchronizationAudit")


if __name__ == "__main__":
    main()
