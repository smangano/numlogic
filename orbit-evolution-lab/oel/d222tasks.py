"""D2.22 public task census. Provenance is kept out of the search interface."""
import ast
from hashlib import sha256
from itertools import permutations
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[2]
D2 = ROOT / "orbit-evolution-lab/examples/d2"
HERE = D2 / "d222"
BASE = "ced47bcbaf4e7de4fe73699a724632f9b828bb08"
PIN = "97cf29a5b78d2498a8974b0e44b01548f61288d881c162514cf2e0bbab45ecda"
SINGLE = re.compile(r"^theorem cycles\d* : (?:SmallMachineBound\.)?Cycles (\d+) :=")
GROUP = re.compile(r"^theorem family : ∀ c ∈ \[([0-9, ]+)\], Cycles c :=")


def rows(code):
    return [list(divmod(code // 6**i % 6, 2)) for i in range(6)]


def family(code):
    """Same equivalence as orbitlab.scan.family. Ignore the starting state."""
    tab = rows(code)
    return min("".join(str(2*order.index(dest)+out)
                       for q in order for dest, out in tab[2*q:2*q+2])
               for order in permutations(range(3)))


def retired():
    # Read only the two public set literals. Never build or read a split.
    path = ROOT / "orbit-lab/orbitlab/proof_data.py"
    defs = {n.targets[0].id: n.value for n in ast.parse(path.read_text()).body
            if isinstance(n, ast.Assign) and isinstance(n.targets[0], ast.Name)}
    return set(ast.literal_eval(defs["CONTROLS"])) | ast.literal_eval(defs["RETIRED"].right)


def sites():
    # Fixed public syntax at the pinned base. This is not a general Lean parser.
    files = [*sorted((ROOT / "lean").glob("SmallMachine*.lean")),
             *(D2 / f"D27{label}.lean" for label in ("Guided", "Ordered", "Random")),
             *sorted((D2 / "d213-proofs").glob("Scanner*.lean")), D2 / "d214/D214Examples.lean"]
    for path in files:
        lines = path.read_text().splitlines()
        for i, line in enumerate(lines):
            m = SINGLE.match(line) or GROUP.match(line)
            if not m:
                continue
            if i+1 < len(lines) and "repeat_of_bounded" in lines[i+1]:
                kind = "bound"
            elif path.is_relative_to(D2) or "checked.cycles" in line:
                kind = "certificate"
            else:
                kind = "whole goal"
            site = dict(path=str(path.relative_to(ROOT)), line=i+1, kind=kind)
            for code in map(int, m[1].split(",")):
                yield code, site


def catalog():
    allowed = {family(c) for c in retired()}
    groups = {}
    for code, site in sites():
        if family(code) in allowed:
            groups.setdefault(code, []).append(site)
    tasks = []
    for code, sources in sorted(groups.items()):
        kind = next(k for k in ("bound", "certificate", "whole goal")
                    if any(s["kind"] == k for s in sources))
        tasks.append(dict(code=code, rows=rows(code), family=family(code), kind=kind, sites=sources))
    return dict(base=BASE, tasks=tasks)


def render(obj):
    return json.dumps(obj, indent=2, sort_keys=True) + "\n"


def check():
    # Training and verification only see the pinned artifact. The extractor is
    # a separate provenance audit, so line edits on main cannot move the tasks.
    raw = (HERE / "tasks.json").read_bytes()
    if sha256(raw).hexdigest() != PIN:
        raise ValueError("D2.22 task list changed since the pre-run publication")
    return json.loads(raw)


def audit_sites():
    if catalog() != check():
        raise ValueError(f"D2.22 locations differ. Audit sources at {BASE}.")
