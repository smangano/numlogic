"""Which documented command builds which Lean module?  Source-only, about a second.

Written for the review of Codex's 12:33 UTC post of 2026-12-23 (an index for the
Lean guide, and the build command of the 72 Mathlib ranking modules).
Run from the repository root:  python3 claude/review/checks/build_coverage.py

It reads file names, import lines and the module lists inside the audit scripts.
It runs no Lean.  Numbers are a snapshot of the checkout it is run on.

 1. The module counts in lean/ and mathlib/.
 2. The rank audit: its Mathlib list equals the 72 ranking files in mathlib/, and
    its Std list contains every lean/ module those 72 import.
 3. The Std ranking modules outside the rank audit are exactly the targets of
    paper/check-independent-heads.py.  That runner builds its names from pieces,
    so a search for whole module names does not find it.
 4. How many Std ranking modules the Lean 4.34.1 head transfer reaches.
 5. What lean/README.md names: the audit scripts, the module table, the build blocks.
 6. Every source that the guide's Mathlib block names, and whether it exists there.
 7. Which audit scripts replay in leanchecker.
 8. The imports behind "40338 uses 13814".
"""
import re
import runpy
import subprocess
from pathlib import Path

std = {p.stem: p for p in Path("lean").glob("*.lean")}
ml = {p.stem: p for p in Path("mathlib").glob("*.lean")}
heads = {p.stem: p for p in Path("paper/heads434").glob("*.lean")}
both = {**std, **ml}
imports = {m: set(re.findall(r"^import ([\w.]+)", p.read_text(), re.M)) for m, p in {**both, **{"heads434/" + k: v for k, v in heads.items()}}.items()}
word = re.compile(r"[A-Za-z][A-Za-z0-9_]*")


def closure(seed):
    out, todo = set(), list(seed)
    while todo:
        m = todo.pop()
        if m not in out and m in both:
            out.add(m)
            todo.extend(imports[m])
    return out


def rank(names):
    return {m for m in names if m.startswith("SmallMachineRank")}


commit = subprocess.check_output(["git", "rev-parse", "--short", "HEAD"], text=True).strip()
print(f"checkout {commit}")
print(f"1. lean/ {len(std)} modules, {len(rank(std))} of them ranking.  mathlib/ {len(ml)} modules, {len(rank(ml))} of them ranking.")

audit = Path("experiments/SmallMachineRankAudit.py").read_text()
a_std = audit.split('MODULES = """')[1].split('"""')[0].split()
a_ml = audit.split('MATHLIB_MODULES = """')[1].split('"""')[0].split()
assert len(a_ml) == len(set(a_ml)) and set(a_ml) == rank(ml), "the audit's Mathlib list differs from the files"
needed = closure(rank(ml)) & std.keys()
assert needed <= set(a_std), sorted(needed - set(a_std))
print(f"2. rank audit: {len(a_std)} Std modules ({len(rank(a_std))} ranking) and {len(a_ml)} Mathlib modules, equal to the files.")
print(f"   The 72 import {len(needed)} lean/ modules, all in the audit's Std list.")

targets = set(runpy.run_path("paper/check-independent-heads.py", run_name="not_main")["TARGETS"])
outside = rank(std) - set(a_std)
assert outside == targets, (sorted(outside - targets), sorted(targets - outside))
named = [f for f in subprocess.check_output(["git", "ls-files", "*.py"], text=True).split()
         if outside & set(word.findall(Path(f).read_text(errors="replace")))]
print(f"3. {len(outside)} Std ranking modules are outside the rank audit.  They are exactly the targets of")
print(f"   paper/check-independent-heads.py.  Scripts that contain one of those names in full: {named}")

reach = set()
for m in heads:
    reach |= closure(imports["heads434/" + m])
print(f"4. the 4.34.1 head transfer reaches {len(rank(reach))} of the {len(rank(std))} Std ranking modules.")

guide = Path("lean/README.md").read_text()
lines = guide.splitlines()
start = next(i for i, l in enumerate(lines) if l.startswith("## Check the Lean proofs"))
first = next(i for i, l in enumerate(lines) if l.startswith("## ") and i > 0)
table = set(word.findall("\n".join(lines[:first]))) & both.keys()
blocks = closure(set(word.findall("\n".join(lines[start:]))) & both.keys())
print(f"5. lean/README.md: the module table lists {len(table & std.keys())} of {len(std)} lean/ modules and {len(table & ml.keys())} of {len(ml)} mathlib/ modules.")
print(f"   Its build blocks reach {len(blocks & std.keys())} lean/ modules and {len(blocks & ml.keys())} mathlib/ modules, imports included.")
audits = sorted(p for p in Path("experiments").glob("*Audit*.py") if re.search(r'"-o"|\.olean', p.read_text()))
print("   Lean audit scripts in experiments/ and whether the guide names them:")
for p in audits:
    print(f"     {p.name:34} {'named' if p.name in guide else 'NOT NAMED'}")
print(f"   The guide names a ranking module of mathlib/: {bool(rank(ml) & set(word.findall(guide)))}")

block = guide[guide.index("lake env bash"):]
block = block[:block.index("do\n")]
sources = re.findall(r"(?:mathlib/)?Collatz\w+", block)
print("6. the guide's Mathlib block runs `cd \"$NUMLOGIC\"` and then compiles, relative to the repository root:")
for s in sources:
    here = Path(s + ".lean").is_file()
    print(f"     {s + '.lean':40} {'exists' if here else 'MISSING' + ('  (it is at lean/' + s + '.lean)' if Path('lean', s + '.lean').is_file() else '')}")

every = [p for p in sorted(Path("experiments").glob("*Audit*.py")) + sorted(Path("claude/machines").glob("audit_*.py")) + sorted(Path("paper").glob("check-*.py"))
         if re.search(r'"lean"|lean -o|\[.lean.', p.read_text())]
replay = [p.name for p in every if "leanchecker" in p.read_text()]
print(f"7. {len(every)} audit and check scripts call lean.  {len(replay)} of them also replay in leanchecker:")
print(f"     {replay}")
print(f"   SmallMachineRankAudit.py replays: {'SmallMachineRankAudit.py' in replay}")

m40 = {m for m in std if m.startswith("SmallMachine40338")}
full = closure(m40) - m40
proof = closure(m40 - {"SmallMachine40338Census"}) - m40


def from_13814(names):
    return sum(m.startswith("SmallMachine13814") for m in names)


print(f"8. 40338: {len(m40)} modules.  They import {len(full)} other modules, {from_13814(full)} of them named SmallMachine13814*.")
print(f"   Without the census file: {len(proof)} other modules, {from_13814(proof)} of them named SmallMachine13814*.")
print("All checks passed.")
