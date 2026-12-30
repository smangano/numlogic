"""D2.14. Standalone finite grammar, proof search and Lean emitter.

No scanner, file I/O, learned parameters, instance data or external solver.
The human priors are the local obligations, term grammar, induction method
and elementary inference rules. Only Lean can accept the resulting proof.
"""

from dataclasses import dataclass
from itertools import product
import json


# Evaluation and Lean syntax of each primitive, with positional arguments.
FOLDS = {
    "fee": (lambda f, t: f, "{0}"),
    "tail": (lambda f, t: t, "{1}"),
    "min": (min, "min ({0}) ({1})"),
    "max": (max, "max ({0}) ({1})"),
    "mul": (lambda f, t: f*t, "({0}) * ({1})"),
    "add": (lambda f, t: f+t, "({0}) + ({1})"),
}
ENVELOPES = {
    "id": (lambda n: n, "{0}"),
    "succ": (lambda n: n+1, "({0}) + 1"),
    "linear": (lambda n: 2*n+1, "2 * ({0}) + 1"),
    "square": (lambda n: n*n+1, "({0}) ^ 2 + 1"),
    "pow2": (lambda n: 2**n, "2 ^ ({0})"),
}
INDICES = {
    "i": (lambda i, g: i, "{0}"),
    "g": (lambda i, g: g, "{1}"),
    "i+g": (lambda i, g: i+g, "({0}) + {1}"),
    "i%g": (lambda i, g: i % g if g else i, "({0}) % {1}"),
    "i*2": (lambda i, g: 2*i, "({0}) * 2"),
    "i*g": (lambda i, g: i*g, "({0}) * {1}"),
}
RELATIONS = {
    "any": (lambda a, b: True, "True"),
    "ge": (lambda a, b: a >= b, "{0} ≥ {1}"),
    "le": (lambda a, b: a <= b, "{0} ≤ {1}"),
    "eq": (lambda a, b: a == b, "{0} = {1}"),
    "lt": (lambda a, b: a < b, "{0} < {1}"),
}
GUARDS = {"any": 0, "positive": 1}


def fold_failure(op, guard, envelope):
    combine, bound = FOLDS[op][0], ENVELOPES[envelope][0]
    for x, tail, fee in product(range(32), range(7), range(GUARDS[guard], 5)):
        if x == 0:
            fails = bound(tail) <= 0
        else:
            fails = x//2 < bound(tail) and x >= bound(combine(fee, tail))
        if fails:
            return dict(x=x, tail=tail, fee=fee)
    return None


def screen():
    folds = [dict(op=op, guard=h, envelope=e, counterexample=fold_failure(op, h, e))
             for op, h, e in product(FOLDS, GUARDS, ENVELOPES)]
    timing = []
    for k, h in product(INDICES, GUARDS):
        t = INDICES[k][0]
        times = [(i, g, t(i+1, g)-t(i, g))
                 for i, g in product(range(6), range(GUARDS[h], 5))]
        collision = next((dict(i=i, g=g) for i, g, d in times if d <= 0), None)
        alignment = next((dict(i=i, g=g) for i, g, d in times if d != g), None)
        timing.append(dict(index=k, guard=h, collision=collision, alignment=alignment))
    relations = []
    for k, (rel, _) in RELATIONS.items():
        pairs = [(a, b) for a, b in product(range(4), repeat=2) if rel(a, b)]
        bad = next((dict(new=a, old=b) for a, b in pairs if a > b), None)
        relations.append(dict(relation=k, permitted=len(pairs), counterexample=bad))
    return dict(folds=folds, timing=timing, relations=relations)


def proposals(table, omit):
    # Reuse equivalent premises across combinations. A survivor is a
    # conjecture, including for inputs outside the finite screens.
    relations = sorted(table["relations"], key=lambda r: -r["permitted"])
    for f, t, r in product(table["folds"], table["timing"], relations):
        if f["counterexample"] or t["collision"] or t["alignment"] or r["counterexample"]:
            continue
        candidate = dict(op=f["op"], guard=f["guard"], envelope=f["envelope"],
                         index=t["index"], stride=t["guard"], relation=r["relation"])
        if omit not in candidate.values():
            yield candidate


@dataclass(frozen=True)
class Rule:
    name: str
    result: str
    premises: tuple
    description: str
    proof: str  # @0, @1, ... refer to matched premises


def digit_lemma(c):
    """Strong induction on a natural with one varying parameter.

    For exponential expressions allow a one-unit increase in the exponent
    and try monotonicity. All arithmetic side conditions are Lean goals.
    """
    e = ENVELOPES[c["envelope"]][1].format
    combine = FOLDS[c["op"]][1].format
    node = "next q (x%2)"
    tail = f"p ({node}) (x/2)"
    new = combine("fee q (x%2)", tail)
    tactics = []
    if c["guard"] == "positive":
        tactics.append("have hfee := charge q (x%2)")
    if c["envelope"] == "pow2":
        tactics += [f"have hmono : 2 ^ ({tail} + 1) ≤ 2 ^ ({new}) :=",
                    "  Nat.pow_le_pow_right (by decide) (by omega)",
                    "rw [Nat.pow_succ] at hmono"]
    arithmetic = "\n      ".join([*tactics, "omega"])
    return f"""∀ q x, x < {e('p q x')} := by
    intro q x
    induction x using Nat.strongRecOn generalizing q with
    | ind x ih =>
      by_cases hz : x = 0
      · subst x
        exact by first | omega | exact Nat.two_pow_pos _
      have hx : 0 < x := by omega
      have sub := ih (x/2) (by omega) ({node})
      rw [fold q x hx]
      {arithmetic}"""


def rules(c):
    """Ground an elementary rule library on a finite set of sequences."""
    env = ENVELOPES[c["envelope"]][1].format
    yield Rule("induction", "cover", (), "Every value is below its measurement envelope.",
               digit_lemma(c))
    yield Rule("arithmetic", "later", (), "Each sample is later than its predecessor.",
               "∀ i, t i < t (i+1) := by intro i; unfold t; simp only [Nat.succ_mul]; omega")
    yield Rule("arithmetic", "align", (), "Samples are exactly g ticks apart.",
               "∀ i, t (i+1) = t i + g := by intro i; unfold t; simp only [Nat.succ_mul]")
    yield Rule("comparison", "lag P", (), "The comparison implies nonincrease over g ticks.",
               "∀ i, p 0 (s (i+g)) ≤ p 0 (s i) := by intro i; have := change i; omega")

    # Universe closed under sampling and two levels of unary maps.
    names = {"X": "values", "P": "measurements", "E": "envelopes"}
    streams = {}
    for suffix, arg in (("", "i"), ("'", "(t i)")):
        x, p, e = (k+suffix for k in names)
        streams[x] = f"s {arg}"
        streams[p] = f"p 0 ({streams[x]})"
        streams[e] = env(streams[p])
        label = "sampled " if suffix else ""
        for a, b, fun in ((x, p, "p 0"), (p, e, "fun n => " + env("n"))):
            yield Rule("image", "bounded "+b, ("bounded "+a,),
                       f"The {label}{names[b[0]]} have finite range.",
                       f"Bdd (fun i => {streams[b]}) := image ({fun}) @0")
        yield Rule("specialize", "below "+x, ("cover",),
                   f"The {label}values lie below their envelopes.",
                   f"∀ i, {streams[x]} < {streams[e]} := fun i => @0 0 ({streams[x]})")
        yield Rule("smaller", "bounded "+x, ("below "+x, "bounded "+e),
                   f"The {label}values have finite range.",
                   f"Bdd (fun i => {streams[x]}) := smaller (v := fun i => {streams[e]}) @0 @1")

    for a, term in streams.items():
        label = ("sampled " if a.endswith("'") else "") + names[a[0]]
        seq = f"(fun i => {term})"
        yield Rule("down", "bounded "+a, ("down "+a,), f"The {label} are bounded above.",
                   f"Bdd {seq} := down @0")
        yield Rule("pigeon", "hit "+a, ("bounded "+a,), f"Two {label} are equal.",
                   f"Hit {seq} := pigeon @0")
        if not a.endswith("'"):
            yield Rule("rewrite", "down "+a+"'", ("lag "+a, "align"),
                       f"The sampled {label} never rise.",
                       f"∀ i, {seq} (t (i+1)) ≤ {seq} (t i) := by\n"
                       "    intro i\n    rw [@1 i]\n    exact @0 (t i)")
            yield Rule("pull", "hit "+a, ("later", "hit "+a+"'"),
                       f"Two {label} at strictly ordered original times are equal.",
                       f"Hit {seq} := pull (u := {seq}) (t := t) @0 @1")


def derive(library, goal):
    """Forward saturation. Retain one shortest-round justification per fact."""
    known = {}
    while True:
        fresh = {r.result: r for r in library if r.result not in known
                 and all(p in known for p in r.premises)}
        if not fresh:
            break
        known.update(fresh)
    if goal not in known:
        return None
    needed = {goal}
    for fact, r in reversed(list(known.items())):
        if fact in needed:
            needed.update(r.premises)
    steps, lines, ids = [], [], {}
    for fact, r in known.items():
        if fact not in needed:
            continue
        ids[fact] = number = len(steps)+1
        deps = [ids[p] for p in r.premises]
        steps.append(dict(id=number, rule=r.name, fact=r.description, uses=deps))
        proof = r.proof
        for i, dep in enumerate(deps):
            proof = proof.replace(f"@{i}", f"h{dep}")
        lines.append(f"  have h{number} : {proof}")
    lines.append(f"  exact h{ids[goal]}")
    return steps, len(known), "\n".join(lines)


def find(table, omit=None):
    for c in proposals(table, omit):
        proof = derive([r for r in rules(c) if r.name != omit], "hit X")
        if proof:
            return c, proof
    return None


def emit(c, lines):
    fold = FOLDS[c["op"]][1].format("fee q (x%2)", "p (next q (x%2)) (x/2)")
    index = INDICES[c["index"]][1].format("i", "g")
    rel = RELATIONS[c["relation"]][1].format("p 0 (s (i+g))", "p 0 (s i)")
    hypotheses = [f"(fold : ∀ q x, 0 < x → p q x = {fold})"]
    if c["guard"] == "positive":
        hypotheses.append("(charge : ∀ q b, 0 < fee q b)")
    if c["stride"] == "positive":
        hypotheses.append("(stride : 0 < g)")
    hypotheses.append(f"(change : ∀ i, {rel})")
    assumptions = "\n    ".join(hypotheses)
    return f"""import D214Base

-- Emitted by the D2.14 grammar and deduction search.
namespace D214

theorem recovered (p next fee : Nat → Nat → Nat) (s : Nat → Nat) (g : Nat)
    {assumptions} :
    ∃ i j, i < j ∧ s i = s j := by
  let t : Nat → Nat := fun i => {index}
{lines}

end D214
"""


def search():
    table = screen()
    solution = find(table)
    if solution is None:
        raise ValueError("no derivation in this grammar")
    c, (steps, facts, lines) = solution
    removed = ("add", "pow2", "i*g", "down", "image", "smaller", "pigeon", "pull")
    ablations = [dict(remove=k, proved=find(table, k) is not None) for k in removed]
    return dict(search=dict(**table, chosen=c, steps=steps, facts=facts, ablations=ablations),
                source=emit(c, lines))


if __name__ == "__main__":
    print(json.dumps(search(), sort_keys=True))
