"""Emit independently kernel-checkable data for validation and pilot readers."""


def _cases(values, index="_i"):
    arms = [f"| {i} => {v}" for i, v in enumerate(values[:-1])]
    return f"match {index}.val with " + " ".join(arms + [f"| _ => {values[-1]}"])


def _tree(rows):
    # Tuples already sort in the same order as Index's mixed-radix keys.
    if not rows:
        return ".nil"
    k = len(rows) // 2
    q, u, v, e, d = rows[k]
    row = f"(⟨{q}, {u}, {v}, {str(e).lower()}⟩, {d})"
    return f"(.node {_tree(rows[:k])} {row} {_tree(rows[k+1:])})"


def _submission(code, result, validation=True, words=()):
    graph, proof = result.graph, result.proof
    joint = graph.joint
    n, m = len(joint.moves), joint.states
    labels = _cases([v if v is not None else 0 for v in joint.label])
    steps = _cases([f"if b = 0 then {u} else {v}" for u, v in joint.step])
    evidence = dict(((i, j), x) for i, j, x in graph.witnesses)
    if (len(evidence) != len(graph.witnesses) or set(graph.edges) != set(evidence)
            or any(type(i) is not int or not 0 <= i < n or type(j) is not int
                   or not 0 <= j < n or type(x) is not int or x < 0
                   for i, j, x in graph.witnesses)):
        raise ValueError("invalid edge evidence")

    def row(i):
        cells = [f"some {evidence[i, j]}" if (i, j) in evidence else "none"
                 for j in range(n)]
        return "(" + _cases(cells, "_j") + ")"

    witnesses = _cases([row(i) for i in range(n)])
    a, b = proof.rate.numerator, proof.rate.denominator
    budget = b * proof.allowance
    if budget.denominator != 1:
        raise ValueError("expected an integral scaled allowance")
    source = f"""
namespace Test{code}

def witness (_i _j : Fin {n}) : Option Nat :=
  {witnesses}

def graph : Graph {n} where
  move _i := {_cases(joint.moves)}
  edge i j := (witness i j).isSome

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
    let x := (witness i j).getD 0
    vertex x = i ∧ vertex (tick {code} x) = j := by
  decide +kernel

theorem feasible : Certificate graph ({a}) {b} {budget} potential := by decide +kernel
theorem bound (x t : Nat) :
    {b} * ((width (run {code} x t) : Int) - width x) ≤ ({a}) * t + {budget} :=
  tracks.bound feasible x t

"""
    if validation:
        source += f"""
-- Corruption controls, including an overstatement of the actual move.
example : ¬ MoveCheck {code} reader (fun u => graph.move (label u) + 1) pairs := by
  decide +kernel
example : ¬ Indexed {code} reader (fun _ => true) (fun _ _ => none) tree 0 := by
  decide +kernel
example : ¬ Indexed {code} reader (fun _ => true) graph.table .nil 0 := by
  decide +kernel
"""
    for k, word in enumerate(words):
        source += f"""
theorem excludes{k} (x t : Nat) : trace {code} x t ≠ {list(word)} :=
  tracks.excludes (by decide +kernel) x t
#print axioms excludes{k}
"""
    return source + f"""
#print axioms bound
#print axioms realized
end Test{code}
"""


HEADER = """import OELGroupingMoves
import OELCoverageIndex
open SmallMachineSlow
open SmallMachineRegular (width)
open OELCoverage (Reader last Index Indexed)
open OELGrouping
"""


def emit(cases):
    from .grouping_validation import CONTROLS
    parts = []
    for code, _, result in cases:
        if code not in CONTROLS:
            raise ValueError("validation controls only")
        parts.append(_submission(code, result))
    return HEADER + "".join(parts)


def emit_proof(code, result, words=()):
    """One namespace per module. No machine-specific example or control imports."""
    if type(code) is not int or not 0 <= code < 6**6:
        raise ValueError("bad machine code")
    words = tuple(tuple(w) for w in words)
    if any(type(m) is not int for w in words for m in w):
        raise ValueError("non-integer move")
    return HEADER + _submission(code, result, validation=False, words=words)
