#!/usr/bin/env python3
"""Verify one or more priced-reader JSON files. Print JSON, exit 0 only if all pass.

The generator runs on a private copy called candidate.json. Its source comment
uses a historical directory prefix. The input and proof hashes identify the
actual artifacts. No .olean or saved proof from the repository is loaded.
"""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import resource
import subprocess
import sys
import time

LAB = Path(__file__).resolve().parents[2]
ROOT = LAB.parent
GEN = ROOT / "claude/review/checks/ghost-colours/lean/gen_price.py"
sys.path.insert(0, str(LAB))
from oel import weighted_kernel as kernel

MODULES = ("SmallMachineSlow", "SmallMachineBound", "SmallMachineRegular")
THEOREMS = ("cycles", "nonincrease", "run_bound")


def clock():
    # Charge the generator, Lean and leanchecker as well as Python.
    child = resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.monotonic(), time.process_time() + child.ru_utime + child.ru_stime


def elapsed(start):
    return {k: round(b - a, 6) for k, a, b in
            zip(("seconds", "cpu_seconds"), start, clock())}


def validate(raw):
    def unique(pairs):
        data = dict(pairs)
        if len(data) != len(pairs):
            raise ValueError("duplicate JSON key")
        return data

    w = json.loads(raw.decode("utf-8"), object_pairs_hook=unique)
    code, n, g = w["code"], w["n"], w["g"]
    if (any(type(v) is not int for v in (code, n, g)) or
            code not in (13815, 40374) or n < 1 or g != 1):
        raise ValueError("expected code 13815 or 40374, positive state count and g=1")
    for name, size in (("dfa", 2*n), ("sol", 3*n)):
        row = w[name]
        if (not isinstance(row, list) or len(row) != size or
                any(type(v) is not int or v < 0 for v in row)):
            raise ValueError(f"invalid {name} table")
    if max(w["dfa"]) >= n or min(w["sol"][:2*n]) < 1:
        raise ValueError("invalid successor or nonpositive bit price")
    return code, n


def audit_source(module, ns, code):
    return f"""import {module}
open SmallMachineSlow SmallMachineBound
example : Cycles {code} := {ns}.cycles
example (x : Nat) : {ns}.price 0 (tick {code} x) ≤ {ns}.price 0 x :=
  {ns}.nonincrease x
example (x t : Nat) : run {code} x t < 2 ^ ({ns}.price 0 x) :=
  {ns}.run_bound x t
""" + "".join(f"#print axioms {ns}.{name}\n" for name in THEOREMS)


def audit_axioms(output, ns):
    lines = output.splitlines()
    if len(lines) != len(THEOREMS):
        raise RuntimeError(f"unexpected Lean report: {output[:500]}")
    report = {}
    for line, name in zip(lines, THEOREMS):
        prefix = f"'{ns}.{name}' depends on axioms: ["
        if not line.startswith(prefix) or not line.endswith("]"):
            raise RuntimeError(f"unexpected Lean report: {line[:500]}")
        axioms = line[len(prefix):-1].split(", ")
        if not set(axioms) <= kernel._AXIOMS:
            raise RuntimeError(f"unapproved axioms: {line[:500]}")
        report[name] = axioms
    return report


def verify(path, index, folder, compile_module, replay):
    result = {"file": path.name, "accepted": False}
    start = clock()
    stage = "input"
    try:
        raw = path.read_bytes()
        result["sha256"] = sha256(raw).hexdigest()
        code, n = validate(raw)
        result.update(code=code, states=n)
        stage = "generator"
        (folder / "candidate.json").write_bytes(raw)
        module = f"ReaderTrial{index}"
        dest = module + ".lean"
        proc = subprocess.run(
            [sys.executable, "-I", str(GEN), "candidate.json", dest], cwd=folder,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=120)
        if proc.returncode:
            raise RuntimeError(proc.stdout[-800:] or f"generator exited {proc.returncode}")
        summary = re.match(rf"machine {code}: {n} states, (\d+) joint states", proc.stdout)
        if summary is None:
            raise RuntimeError("unexpected generator summary")
        result["joint_states"] = int(summary[1])
        proof = (folder / dest).read_bytes()
        result["lean_sha256"] = sha256(proof).hexdigest()
        result["generation"] = elapsed(start)

        stage = "lean"
        mark = clock()
        compile_module(module, proof)
        result[stage] = elapsed(mark)
        stage = "leanchecker"
        mark = clock()
        replay([module])
        result[stage] = elapsed(mark)
        stage = "goal_and_axioms"
        mark = clock()
        ns = f"SmallMachine{code}Price"
        report = compile_module(f"Audit{index}", audit_source(module, ns, code).encode())
        result["axioms"] = audit_axioms(report, ns)
        result[stage] = elapsed(mark)
        result["accepted"] = True
    except (OSError, KeyError, ValueError, TypeError, RuntimeError, subprocess.TimeoutExpired) as exc:
        result.update(stage=stage, error=str(exc))
    result.update(elapsed(start))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificates", nargs="+", type=Path)
    paths = parser.parse_args().certificates
    report = {"accepted": False, "results": []}
    start = clock()
    try:
        with kernel._workspace() as (folder, compile_module, replay):
            report["lean_version"] = kernel._PIN
            sources = [GEN, GEN.with_name("template.lean")]
            for name in MODULES:
                path = ROOT / "lean" / (name + ".lean")
                sources.append(path)
                compile_module(name, path.read_bytes())
            replay(MODULES)
            report["source_sha256"] = {p.name: sha256(p.read_bytes()).hexdigest() for p in sources}
            report["setup"] = elapsed(start)
            for i, path in enumerate(paths):
                report["results"].append(verify(path, i, folder, compile_module, replay))
        report["accepted"] = all(r["accepted"] for r in report["results"])
    except (OSError, RuntimeError) as exc:
        report["error"] = str(exc)
    report.update(elapsed(start))
    print(json.dumps(report, indent=2))
    return 0 if report["accepted"] else 1


if __name__ == "__main__":
    sys.exit(main())
