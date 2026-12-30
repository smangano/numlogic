"""Post-search application of a freshly generated, trusted D2.14 schema.

Compile and replay the schema before loading any scanner dependencies or
example data. Only the old M14 claims are used, never their proof bodies.
"""

import json
from pathlib import Path

from . import weighted_kernel


_LAB = Path(__file__).resolve().parents[1]
_LEAN = _LAB / "lean"
_FIXTURES = _LAB / "examples" / "m14"

# One-based inclusive ranges in the sources pinned by weighted_kernel._core.
# Import just the scanner, the goal definition, run_add and stack semantics.
# In particular, no repetition theorem is available from any of these files.
_SCANNER_LINES = {
    "SmallMachineSlow": ((1, 1), (12, 64)),
    "SmallMachineBound": ((1, 1), (10, 14)),
    "SmallMachinePump": ((1, 1), (12, 13), (118, 119)),
    "SmallMachineGrowth": ((1, 1), (14, 81)),
}


def _scanner_source(name):
    lines = weighted_kernel._core(name).splitlines(keepends=True)
    parts = [b"".join(lines[first-1:last]) for first, last in _SCANNER_LINES[name]]
    return b"\n".join([*parts, f"end {name}\n".encode()])


_LOCAL = """import D214Schema
import SmallMachineBound
import OELStep

open OELStep SmallMachineBound SmallMachineSlow SmallMachinePump

theorem D214.fromValid {c g : Nat} {r : Reader} {tab : List Node}
    (h : Valid c g r tab) : Cycles c := by
  refine ⟨h.1, fun x => D214.recovered (price r) (advance r) (pay r) (run c x) g
    (price_step r) h.pay_pos h.2.1 ?_⟩
  intro i
  rw [run_add]
  exact h.nonincrease _
"""


def _case(code):
    from . import d27lean, priced, scanner

    claim = json.loads((_FIXTURES / f"{code}.json").read_bytes())["candidate"]
    if claim["format"] != "oel.m14.claim.v1" or claim["method"] != "priced":
        raise ValueError("expected a priced M14 claim")
    rows, args = claim["rows"], claim["args"]
    table = scanner.table(rows)
    if sum((2*q+b) * 6**i for i, (q, b) in enumerate(table)) != code:
        raise ValueError("fixture rows do not encode the requested scanner")
    priced.validate(args)
    gap = args["gap"]
    # D2.7's suffix builder is independent of the M14 prefix evidence.
    nodes = d27lean._credits(table, args)
    entries = ",\n".join(f"  ⟨{w}, {a}, {t}, {zero}, {pos}⟩"
                         for w, a, t, zero, pos in nodes)
    metadata = dict(code=code, gap=gap, rows=rows, reader=args, credits=len(nodes))
    source = f"""
namespace D214.C{code}

def reader : Reader := ⟨{args['next']}, {args['pay']}, {args['end']}⟩
def credits : List Node := [
{entries}]

theorem checked : Valid {code} {gap} reader credits := by decide +kernel
theorem cycles : Cycles {code} := D214.fromValid checked

end D214.C{code}
"""
    return metadata, source


def _audit(compile_module, module, names):
    source = f"import {module}\n" + "".join(f"#print axioms {name}\n" for name in names)
    lines = compile_module(module + "Audit", source.encode()).splitlines()
    if len(lines) != len(names):
        raise RuntimeError("incomplete Lean axiom report")
    for name, line in zip(names, lines):
        if line == f"'{name}' does not depend on any axioms":
            continue
        prefix = f"'{name}' depends on axioms: ["
        if not line.startswith(prefix) or not line.endswith("]"):
            raise RuntimeError(f"unexpected Lean report: {line}")
        if not set(line[len(prefix):-1].split(", ")) <= weighted_kernel._AXIOMS:
            raise RuntimeError(f"unexpected axioms: {line}")


def apply(schema_source: str) -> dict:
    """Replay a trusted generator output and check both familiar instances."""
    with weighted_kernel._workspace() as (_, compile_module, check_modules):
        compile_module("D214Base", (_LEAN / "D214Base.lean").read_bytes())
        compile_module("D214Schema", schema_source.encode())
        check_modules(["D214Base", "D214Schema"])
        _audit(compile_module, "D214Schema", ["D214.recovered"])

        compile_module("D214Controls", (_LEAN / "D214Controls.lean").read_bytes())
        check_modules(["D214Controls"])
        _audit(compile_module, "D214Controls",
               ["D214.Controls." + name for name in ("freeBits", "zeroStride", "noComparison")])

        for name in _SCANNER_LINES:
            compile_module(name, _scanner_source(name))
        compile_module("OELStep", (_LEAN / "OELStep.lean").read_bytes())
        compile_module("D214Local", _LOCAL.encode())
        examples = """import D214Local

open OELStep SmallMachineBound

set_option maxRecDepth 8192
set_option maxHeartbeats 0
"""
        cases = []
        targets = ["OELStep.price_step", "OELStep.take_eq", "OELStep.Closed.bound",
                   "OELStep.Valid.nonincrease", "OELStep.Valid.pay_pos", "D214.fromValid"]
        for code in (23649, 315):
            metadata, source = _case(code)
            cases.append(metadata)
            examples += source
            targets.extend([f"D214.C{code}.checked", f"D214.C{code}.cycles"])
        compile_module("D214Examples", examples.encode(), candidate=True)
        check_modules([*_SCANNER_LINES, "OELStep", "D214Local", "D214Examples"])
        _audit(compile_module, "D214Examples", targets)
    return {"D214Local.lean": _LOCAL, "D214Examples.lean": examples, "cases": cases}
