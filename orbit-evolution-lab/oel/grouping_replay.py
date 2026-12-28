"""Turn the fixed validation outputs into independently checkable Lean data."""

from .grouping_validation import CONTROLS


def _cases(values):
    arms = [f"| {i} => {v}" for i, v in enumerate(values[:-1])]
    return "match _i.val with " + " ".join(arms + [f"| _ => {values[-1]}"])


def _tree(rows):
    # Tuples already sort in the same order as Index's mixed-radix keys.
    if not rows:
        return ".nil"
    k = len(rows) // 2
    q, u, v, e, d = rows[k]
    row = f"(⟨{q}, {u}, {v}, {str(e).lower()}⟩, {d})"
    return f"(.node {_tree(rows[:k])} {row} {_tree(rows[k+1:])})"


def _submission(code, result):
    if code not in CONTROLS:
        raise ValueError("validation controls only")
    graph, proof = result.graph, result.proof
    joint = graph.joint
    n, m = len(joint.moves), joint.states
    labels = _cases([v if v is not None else 0 for v in joint.label])
    steps = _cases([f"if b = 0 then {u} else {v}" for u, v in joint.step])
    edges = " ∨ ".join(f"(i = {i} ∧ j = {j})" for i, j in graph.edges)
    xs = [x for _, _, x in graph.witnesses]
    a, b = proof.rate.numerator, proof.rate.denominator
    budget = b * proof.allowance
    if budget.denominator != 1:
        raise ValueError("expected an integral scaled allowance")
    return f"""
namespace Test{code}

def graph : Graph {n} where
  move _i := {_cases(joint.moves)}
  edge i j := decide ({edges})

def label (_i : Fin {m}) : Fin {n} := {labels}
def reader : Reader {m} where
  root := 0
  step _i b := {steps}
  pay _ _ := 1
  finish _ := 0
  label u := (label u).val

def vertex (x : Nat) := label (last reader reader.root x)
def pairs : List (State × Fin {m}) := {list(result.pairs)}
def tree : Index {m} := {_tree(sorted(result.cuts))}
def potential (_i : Fin {n}) : Int := {_cases(proof.potential)}

theorem exactMoves : MoveCheck {code} reader (fun u => graph.move (label u)) pairs := by
  decide +kernel
theorem complete : Indexed {code} reader (fun _ => true) graph.table tree 0 := by
  decide +kernel
theorem tracks : Tracks {code} graph vertex :=
  of_coverage complete.checked.sound (fun _ => rfl) exactMoves.sound

-- No fictitious edges. A concrete input witnesses each submitted pair.
theorem realized : ∀ i j, graph.edge i j = true →
    ∃ x ∈ ({xs} : List Nat), vertex x = i ∧ vertex (tick {code} x) = j := by
  decide +kernel

theorem feasible : Certificate graph ({a}) {b} {budget} potential := by decide +kernel
theorem bound (x t : Nat) :
    {b} * ((width (run {code} x t) : Int) - width x) ≤ ({a}) * t + {budget} :=
  tracks.bound feasible x t

-- Corruption controls, including an overstatement of the actual move.
example : ¬ MoveCheck {code} reader (fun u => graph.move (label u) + 1) pairs := by
  decide +kernel
example : ¬ Indexed {code} reader (fun _ => true) (fun _ _ => none) tree 0 := by
  decide +kernel
example : ¬ Indexed {code} reader (fun _ => true) graph.table .nil 0 := by
  decide +kernel
#print axioms bound
#print axioms realized
end Test{code}
"""


def emit(cases):
    return """import OELGroupingMoves
import OELCoverageIndex
open SmallMachineSlow
open SmallMachineRegular (width)
open OELCoverage (Reader last Index Indexed)
open OELGrouping
""" + "".join(_submission(code, result) for code, _, result in cases)
