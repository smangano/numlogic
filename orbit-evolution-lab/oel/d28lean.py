"""Render the clocks and cycle obstructions, then have Lean replay them."""
from math import gcd
from pathlib import Path

from . import d28clock, d28verify, scanner, weighted_kernel


def _positive(code, moving, t, rows):
    reader = t["reader"]
    nodes, _ = d28clock.product(rows, reader["next"])
    if len(nodes) != t["nodes"]:
        raise ValueError("wrong node count")
    table = ",\n".join(f"  ⟨{q}, {a}, {u}, {r}, {prev}, {str(diff).lower()}⟩"
                        for q, a, u, r, prev, diff in nodes)
    g = t["g"]
    guard = f"tick {code} x ≠ x" if moving else "0 < x"
    return f"""def reader : Reader := ⟨{reader['next']}, {reader['labels']}⟩
def nodes : List Node := [
{table}]

theorem accepted : Valid {code} {g} {str(moving).lower()} reader nodes := by decide +kernel

theorem advances (x : Nat) (hx : {guard}) :
    label reader (tick {code} x) = (label reader x + 1) % {g} :=
  accepted.law x hx
"""


def _restrictions(code, moving, cycles):
    """All moduli, not just those in the comparison. Combine by gcd."""
    parts, deductions = [], []
    divisor = 0
    for i, cycle in enumerate(cycles):
        parts.append(f"theorem cycle{i} : Witness {code} {str(moving).lower()} {list(cycle)} := "
                     "by decide +kernel")
        deductions.append(f"  have h{i} : g ∣ {len(cycle)} := cycle{i}.dvd f g hg law")
        divisor = gcd(divisor, len(cycle))
    if not cycles:
        raise ValueError("expected a witnessed cycle in each scope")
    guard = f"tick {code} x ≠ x" if moving else "0 < x"
    proof = "h0"
    for i in range(1, len(cycles)):
        proof = f"Nat.dvd_gcd ({proof}) h{i}"
    parts.extend(["", "theorem modulus (f : Nat → Nat) (g : Nat) (hg : 2 ≤ g)",
                  f"    (law : ∀ x, {guard} → f (tick {code} x) = (f x + 1) % g) :",
                  f"    g ∣ {divisor} := by", *deductions, "  exact " + proof])
    return "\n".join(parts)


def render(report):
    """For internally regenerated data only. Rendering is not proof replay."""
    parts = ["""import OELClock

/-! D2.8 generated clock and cycle certificates.
A modulus dividing 1 is impossible since the clock has at least two phases.
The modulus theorems quantify over arbitrary functions. The bounded misses
and minimum reader sizes are separate exhaustive checks outside Lean. -/

open OELClock SmallMachineSlow
set_option maxRecDepth 8192
set_option maxHeartbeats 0"""]
    targets = ["OELClock.Valid.return_dvd", "OELClock.Witness.dvd"]
    for case in report["cases"]:
        code = case["code"]
        if type(code) is not int or not 0 <= code < 6**6:
            raise ValueError("invalid scanner code")
        rows = scanner.table(case["rows"])
        if any(2*q+d != code//6**i % 6 for i, (q, d) in enumerate(rows)):
            raise ValueError("scanner table does not match its code")
        for scope in d28clock.SCOPES:
            moving = scope == "moving"
            name = f"Clock{code}{scope.title()}"
            parts.append("namespace " + name)
            cycles = []
            for t in case["trials"]:
                if t["scope"] != scope:
                    continue
                if type(t["g"]) is not int or t["g"] not in d28clock.MODULI:
                    raise ValueError("invalid clock modulus")
                if t["reader"]:
                    d28verify.check_reader(rows, scope, t["g"], t["reader"])
                    parts.append(_positive(code, moving, t, rows).rstrip())
                    targets.extend([name + ".accepted", name + ".advances"])
                elif t["cycle"] and t["cycle"] not in cycles:
                    d28verify.check_cycle(rows, scope, t["g"], t["cycle"])
                    cycles.append(t["cycle"])
            parts.append(_restrictions(code, moving, cycles))
            targets.append(name + ".modulus")
            parts.append("end " + name)
    return "\n\n".join(parts) + "\n", targets


def replay(report):
    source, targets = render(report)
    support = Path(__file__).resolve().parents[1] / "lean" / "OELClock.lean"
    with weighted_kernel._workspace() as (_, compile_module, check_modules):
        compile_module("SmallMachineSlow", weighted_kernel._core("SmallMachineSlow"))
        compile_module("OELClock", support.read_bytes())
        compile_module("D28Clocks", source.encode(), candidate=True)
        meaning = support.parents[1] / "examples" / "d2" / "D28Meaning.lean"
        compile_module("D28Meaning", meaning.read_bytes())
        check_modules(["SmallMachineSlow", "OELClock", "D28Clocks", "D28Meaning"])
        targets.extend(["D28Meaning.parity", "D28Meaning.width1494",
                        "D28Meaning.width18015", "D28Meaning.same_readers"])
        audit = "import D28Meaning\n" + "".join(f"#print axioms {t}\n" for t in targets)
        lines = compile_module("D28Audit", audit.encode()).splitlines()
        if len(lines) != len(targets):
            raise RuntimeError("incomplete Lean clock audit")
        for name, line in zip(targets, lines):
            if line == f"'{name}' does not depend on any axioms":
                continue
            prefix = f"'{name}' depends on axioms: ["
            if not line.startswith(prefix) or not line.endswith("]"):
                raise RuntimeError(f"unexpected Lean report: {line}")
            if not set(line[len(prefix):-1].split(", ")) <= weighted_kernel._AXIOMS:
                raise RuntimeError(f"unexpected axioms: {line}")
    return source
