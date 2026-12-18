"""Rebuild the independent-head reductions and audit their public Lean theorems."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent.parent
LEAN = ROOT / "lean"
TARGETS = ["SmallMachineRank" + name for name in
           ("Cone", "HeadCount", "HeadLift", "HeadBuffer", "Heads", "HeadPattern", "HeadRate",
            "HeadDomain", "HeadProduct", "HeadCanonical", "HeadReduction")]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check(tmp):
    shutil.copyfile(ROOT / "lean-toolchain", tmp / "lean-toolchain")
    env = dict(os.environ, LEAN_PATH=str(tmp))
    lean = ["lean", "-DwarningAsError=true"]
    built = set()
    declarations = []

    def build(mod):
        if mod in built:
            return
        path = tmp / (mod + ".lean")
        shutil.copyfile(LEAN / path.name, path)
        source = path.read_text()
        for dep in re.findall(r"^import ([\w.]+)", source, re.M):
            if (LEAN / (dep + ".lean")).is_file():
                build(dep)
        subprocess.run(lean + ["-o", mod + ".olean", path.name], cwd=tmp, env=env, check=True)
        built.add(mod)
        if mod in TARGETS:
            # Each target declares its public theorems in a single namespace.
            namespace, = re.findall(r"^namespace ([\w.]+)", source, re.M)
            names = re.findall(r"^theorem ([\w.']+)", source, re.M)
            if not names:
                raise RuntimeError("No public theorems found in " + mod)
            declarations.extend(f"{namespace}.{name}" for name in names)

    for mod in TARGETS:
        build(mod)
    (tmp / "Audit.lean").write_text("".join(f"import {m}\n" for m in TARGETS)
                                   + "".join(f"#print axioms {d}\n" for d in declarations))
    report = subprocess.check_output(lean + ["Audit.lean"], cwd=tmp, env=env, text=True)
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
    print(f"{len(built)} Lean modules rebuilt, {len(declarations)} public theorems checked.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="independent-heads-") as folder:
        check(Path(folder))
