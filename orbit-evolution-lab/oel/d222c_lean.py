"""Post-search Lean bridge for the actual learned guards and the direct control."""
from . import d214apply, d222c, d222tasks, weighted_kernel

LAB = d222tasks.D2.parents[1]
CORE = ("SmallMachineSlow", "SmallMachineBound", "SmallMachinePump", "SmallMachineGrowth")
SUPPORT = ("D222cCore", "D222cTrie", "D222cCheck", "D222cDirect")


def _guards(terms, m):
    slots = ["none"]*m
    for i, d in terms:
        if (type(i) is not int or type(d) is not int or not 0 <= i < m
                or not 0 <= d <= 2 or slots[i] != "none"):
            raise ValueError("invalid capacity test")
        slots[i] = f"some {d}"
    if slots[0] != "some 0":
        raise ValueError("missing current-value bound")
    return "["+", ".join(slots)+"]"


def _source(code, run):
    m = run["depth"]
    if type(code) is not int or code not in d222c.CODES or type(m) is not int or not 1 <= m <= 32:
        raise ValueError("unexpected public scanner or depth")
    guard = _guards(run["solution"], m)
    control = run["seed"] == 0
    name = f"D222c{'Return' if control else 'Learned'}{code}_{m}"
    proofs = ["step", "ceiling", "cycles"]
    intro = f"""-- Generated after proposal selection. No scanner-specific module is imported.
import D222c{'Direct' if control else 'Check'}

open D222c SmallMachineSlow SmallMachineBound
namespace {name}

set_option maxHeartbeats 0
set_option maxRecDepth 8192

def tests : List (Option Nat) := {guard}
noncomputable def tables : List Trie := {'directTries' if control else 'columnTries'} {code} {m}
noncomputable def tree (i : Nat) : Trie := tables[i]?.getD .empty

theorem flushes : Flushes {code} := by decide +kernel
"""
    if control:
        if run["solution"] != [[i, 0] for i in range(m)]:
            raise ValueError("incorrect return control")
        proofs.append("back")
        claim = f"""
theorem back (x n : Nat) (hn : {m} ≤ n) (hx : x < 2^n) :
    run {code} x {m} < 2^n :=
  direct flushes {m} (by decide) tree rfl (by decide +kernel) (by decide +kernel)
    (by decide +kernel) x n hn hx

theorem step (x n : Nat) (hn : tests.length ≤ n) (pre : Holds {code} x n tests) :
    Holds {code} (tick {code} x) n tests :=
  by_return back x n hn pre
"""
    else:
        claim = f"""
theorem step (x n : Nat) (hn : tests.length ≤ n) (pre : Holds {code} x n tests) :
    Holds {code} (tick {code} x) n tests :=
  preserve flushes tests rfl tree rfl (by decide +kernel) (by decide +kernel)
    (by decide +kernel) x n hn pre
"""
        if run["solution"] == [[i, 0] for i in range(m)]:
            proofs.append("slide")
            claim += f"""
theorem slide (x n : Nat) (hn : {m} ≤ n)
    (pre : ∀ i < {m}, run {code} x i < 2^n) : run {code} x {m} < 2^n := by
  have post := step x n hn ((consecutive {code} x n {m}).mpr pre)
  have last := post {m-1} 0 rfl
  rw [show run {code} (tick {code} x) {m-1} = run {code} x {m} by
      rw [show {m} = 1 + {m-1} by decide, SmallMachinePump.run_add]; rfl] at last
  exact last
"""
    end = f"""
theorem ceiling (x : Nat) : ∃ b, ∀ t, run {code} x t ≤ b :=
  D222c.ceiling (a := tests) rfl step x

theorem cycles : Cycles {code} := D222c.cycles (a := tests) flushes rfl step

end {name}
"""
    return name, intro+claim+end, [f"{name}.{p}" for p in proofs]


def sources(report):
    unique = {}
    for case in report["cases"]:
        for result in case["runs"]:
            if result["status"] == "closed":
                name, source, proofs = _source(case["code"], result)
                if name in unique and unique[name][0] != source:
                    raise ValueError("different learners need distinct proof names")
                unique[name] = source, proofs
    return unique


def replay(report):
    proofs = sources(report)
    with weighted_kernel._workspace() as (_, build, replay_modules):
        for module in CORE:
            build(module, weighted_kernel._core(module))
        for module in SUPPORT:
            build(module, (LAB / "lean" / (module+".lean")).read_bytes())
        for name, (source, claims) in proofs.items():
            if (d222c.HERE / (name+".lean")).read_text() != source:
                raise ValueError("proof source and saved guard differ")
            build(name, source.encode(), candidate=True)
            d214apply._audit(build, name, claims)
        checks, targets = witnesses(report)
        if (d222c.HERE / "D222cWitnesses.lean").read_text() != checks:
            raise ValueError("concrete witnesses differ")
        build("D222cWitnesses", checks.encode(), candidate=True)
        d214apply._audit(build, "D222cWitnesses", targets)
        replay_modules([*CORE, *SUPPORT, *proofs, "D222cWitnesses"])
    return len(proofs)


def witnesses(report):
    """Check concrete failures on the successful tables with direct Lean iteration."""
    statements = []
    for case in report["cases"]:
        c = case["code"]
        if type(c) is not int or c not in d222c.CODES:
            raise ValueError("unexpected scanner")
        for result in case["runs"]:
            if result["status"] != "closed":
                continue
            m = result["depth"]
            if not result["seed"]:
                for event in result["trace"][:-1]:
                    x, n, t = (event[k] for k in ("x", "n", "m"))
                    if not all(type(v) is int and v > 0 for v in (x, n, t)) or n < t:
                        raise ValueError("invalid control witness")
                    statements.append((f"miss{c}at{t}",
                                       f"{x} < 2^{n} ∧ 2^{n} ≤ run {c} {x} {t}"))
            elif result["seed"] == d222c.search.SEEDS[0] and result["solution"] == [[i, 0] for i in range(m)]:
                for deletion in result["deletions"]:
                    x, n, i = (deletion[k] for k in ("x", "n", "i"))
                    if x == -1:
                        continue
                    if (not all(type(v) is int for v in (x, n, i))
                            or not 0 < i < m or x < 0 or n < m):
                        raise ValueError("invalid deletion witness")
                    statements.append((f"omit{c}at{i}",
                                       f"(∀ j : Fin {m}, j.val ≠ {i} → run {c} {x} j.val < 2^{n}) ∧\n"
                                       f"    2^{n} ≤ run {c} {x} {i} ∧ run {c} {x} {i} < 2^{n+1}"))
    body = ["-- Concrete comparisons use the tick directly, without column certificates.",
            "import SmallMachineSlow", "open SmallMachineSlow", "namespace D222cWitnesses",
            "set_option maxHeartbeats 0", "set_option maxRecDepth 8192", ""]
    for theorem, claim in statements:
        body.extend([f"theorem {theorem} :", f"    {claim} := by decide +kernel", ""])
    body.extend(["end D222cWitnesses", ""])
    return "\n".join(body), [f"D222cWitnesses.{name}" for name, _ in statements]
