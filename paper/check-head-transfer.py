"""Build the independent-head transfer on Nashida's pinned Lean toolchain.

Run python3 paper/check-head-transfer.py to fetch the external sources,
Mathlib cache and build products in a temporary directory. To reuse a
clean checkout, supply --arctic PATH. With --arctic PATH --offline the
existing external build is trusted and no clone or Lake build is run.
With --finite-cover only the common-miss and depth proofs and their local dependencies
are built. This needs Mathlib alone and excludes the Arctic library path.
All selected local modules are built afresh.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from graphlib import TopologicalSorter
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
TRANSFER = ROOT / "paper/heads434"
URL = "https://github.com/harappa/collatz-arctic-interpretation-barriers.git"
REV = "de961be6671b2084ae0189a3572b674c60788456"
TOOLCHAIN = "leanprover/lean4:v4.34.1"
MATHLIB_REV = "d13f23b723b8a846827a245b89c10fc7d3f11612"
UPSTREAM = ["CollatzProof.Arctic.Paper3", "CollatzProof.Arctic.CoreGoodPoint"]
DECLS = ["Collatz.Arctic.Paper.paper_cor_B_4", "Collatz.Arctic.Paper.paper_thm_B_8"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def prepare_mathlib(arctic, tmp, env, offline):
    if arctic is None:
        path = tmp / "mathlib"
        subprocess.run(["git", "clone", "--depth", "1", "--branch", "v4.34.1",
                        "https://github.com/leanprover-community/mathlib4.git", path], check=True)
        packages = path / ".lake/packages"
    else:
        packages = arctic.resolve() / ".lake/packages"
        path = packages / "mathlib"
    rev = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=path, text=True).strip()
    if rev != MATHLIB_REV or subprocess.check_output(["git", "status", "--porcelain"], cwd=path):
        raise RuntimeError(f"Expected a clean checkout of Mathlib {MATHLIB_REV} in {path}")
    if not offline:
        subprocess.run(["lake", "exe", "cache", "get"], cwd=path if arctic is None else arctic,
                       env=env, check=True)
    print(f"{TOOLCHAIN}, Mathlib {rev}, no Arctic imports", flush=True)
    return [path / ".lake/build/lib/lean", *sorted(packages.glob("*/.lake/build/lib/lean"))]


def prepare(path, tmp, env, offline):
    if path is None:
        path = tmp / "arctic"
        subprocess.run(["git", "clone", "--no-checkout", URL, path], check=True)
        subprocess.run(["git", "checkout", "--detach", REV], cwd=path, check=True)
    path = path.resolve()

    def git(*args):
        return subprocess.check_output(["git", *args], cwd=path, text=True).strip()

    if git("rev-parse", "HEAD") != REV or git("status", "--porcelain"):
        raise RuntimeError(f"Expected a clean checkout of {REV} in {path}")
    if (path / "lean-toolchain").read_text().strip() != TOOLCHAIN:
        raise RuntimeError(f"Unexpected toolchain in {path}")
    version = subprocess.check_output(["lean", "--version"], cwd=path, env=env, text=True)
    if "version 4.34.1," not in version:
        raise RuntimeError(version)
    print(version.strip(), flush=True)
    if not offline:
        subprocess.run(["lake", "exe", "cache", "get"], cwd=path, env=env, check=True)
        subprocess.run(["lake", "build", *UPSTREAM], cwd=path, env=env, check=True)
    lib = path / ".lake/build/lib/lean"
    for name in UPSTREAM:
        obj = lib / (name.replace(".", "/") + ".olean")
        if not obj.is_file():
            raise RuntimeError(f"Missing {obj}. Build without --offline first.")
    print(f"Nashida {REV} ({'using existing build' if offline else 'Lake build checked'})", flush=True)
    return [lib, *sorted(path.glob(".lake/packages/*/.lake/build/lib/lean"))]


def public_theorems(source):
    """Track named namespaces and anonymous sections in the transfer modules."""
    stack = []
    for line in source.splitlines():
        start = re.fullmatch(r"(?:noncomputable )?(namespace|section)(?: ([\w.]+))?", line)
        if start:
            stack.append(start[2] if start[1] == "namespace" else "")
        elif re.fullmatch(r"end(?: [\w.]+)?", line):
            stack.pop()
        decl = re.match(r"^(?:theorem|lemma) ([\w.']+)", line)
        if decl:
            yield ".".join([s for s in stack if s] + [decl[1]])


def build(tmp, env, jobs, finite_cover=False):
    graph = TopologicalSorter()
    targets = {p.stem for p in TRANSFER.glob("*.lean")}
    copied = set()
    names = []

    def add(mod):
        if mod in copied:
            return
        copied.add(mod)
        origin = TRANSFER if mod in targets else LEAN
        file = tmp / (mod + ".lean")
        shutil.copyfile(origin / file.name, file)
        source = file.read_text()
        if mod in targets:
            names.extend(public_theorems(source))
        deps = []
        for dep in re.findall(r"^import ([\w.]+)", source, re.M):
            if dep in targets or (LEAN / (dep + ".lean")).is_file():
                add(dep)
                deps.append(dep)
        graph.add(mod, *deps)

    finite_roots = ["FiniteCover", "SyncCover", "DepthExample", "DepthFirst", "DepthControls",
                    "DepthLog", "DepthWidthCap", "LevelTwoDepth", "TailCounter", "OrbitCounter",
                    "UWindowSeparation", "UWindowWait"]
    for mod in (finite_roots if finite_cover else sorted(targets)):
        add(mod)
    targets.intersection_update(copied)
    if not targets or not names:
        raise RuntimeError(f"No transfer theorems found in {TRANSFER}")

    def compile_module(mod):
        # The original Std files also support 4.29 and use a few older aliases.
        flags = ["-DwarningAsError=true"] if mod in targets else ["-Dlinter.deprecated=false"]
        cmd = ["lean", *flags, "-o", mod + ".olean", mod + ".lean"]
        print(f"Building {mod}", flush=True)
        run = subprocess.run(cmd, cwd=tmp, env=env, text=True, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT)
        if run.returncode or mod in targets or "sorry" in run.stdout:
            print(run.stdout, end="", flush=True)
        run.check_returncode()

    graph.prepare()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        tasks = {}
        while graph.is_active():
            for mod in graph.get_ready():
                tasks[pool.submit(compile_module, mod)] = mod
            for task in wait(tasks, return_when=FIRST_COMPLETED).done:
                task.result()
                graph.done(tasks.pop(task))
    print(f"Built {len(targets)} transfer modules and {len(copied) - len(targets)} local dependencies.")
    return sorted(targets), names


def audit(tmp, env, targets, names, finite_cover=False):
    expected = names if finite_cover else [*DECLS, *names]
    modules = targets if finite_cover else [*UPSTREAM, *targets]
    source = "".join(f"import {m}\n" for m in modules)
    source += "".join(f"#print axioms {d}\n" for d in expected)
    (tmp / "Audit.lean").write_text(source)
    run = subprocess.run(["lean", "-DwarningAsError=true", "Audit.lean"], cwd=tmp, env=env,
                         text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(run.stdout, end="")
    run.check_returncode()
    # A long axiom list may wrap, so match declarations rather than physical lines.
    rest = run.stdout.strip()
    for name in expected:
        entry = re.match(re.escape(f"'{name}' ") +
                         r"(?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", rest)
        if not entry:
            raise RuntimeError(f"Unexpected Lean report for {name}")
        if entry[1]:
            unknown = {a.strip() for a in entry[1].split(",")} - ALLOWED
            if unknown:
                raise RuntimeError(f"Unexpected axioms of {name}: {unknown}")
        rest = rest[entry.end():].lstrip()
    if rest:
        raise RuntimeError(f"Unexpected trailing Lean output: {rest}")
    print(f"Checked {len(names)} public local theorems and {len(expected)-len(names)} upstream theorems.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--arctic", type=Path, help="existing clean checkout at the pinned revision")
    parser.add_argument("--offline", action="store_true", help="reuse already built upstream oleans")
    parser.add_argument("--finite-cover", action="store_true", help="check the finite-cover results using Mathlib alone")
    parser.add_argument("--jobs", type=int, default=3, help="parallel local Lean processes (default 3)")
    args = parser.parse_args()
    if args.offline and not args.arctic:
        parser.error("--offline requires --arctic PATH with a completed build")
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    with TemporaryDirectory(prefix="head-transfer-") as folder:
        tmp = Path(folder)
        env = dict(os.environ, ELAN_TOOLCHAIN=TOOLCHAIN)
        env.pop("LEAN_PATH", None)
        setup = prepare_mathlib if args.finite_cover else prepare
        libraries = setup(args.arctic, tmp, env, args.offline)
        env["LEAN_PATH"] = os.pathsep.join(map(str, [tmp, *libraries]))
        env["LEAN_NUM_THREADS"] = "2"
        audit(tmp, env, *build(tmp, env, args.jobs, args.finite_cover), args.finite_cover)
