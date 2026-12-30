"""Try strengthening a single D2.2 word comparison without any history."""
from copy import deepcopy

from . import d2compose, d2counterexamples, d2journal, d2lean, d2memory, d2proof, d2proofmemory

FORMAT = "oel.d2.strengthening.v1"
METHODS = ("guided", "enumerate")


def broken_step(terms):
    """Find a transition out of u ≤ v, even if no word reaches (u,v).

    For a fixed digit, f(u)-g(v)=(a-c)u-c(v-u)+b-d. Try (0,0)
    first. Otherwise make a nonconstant term at least d-b+1.
    """
    op, (_, f), (_, g) = terms
    if op != "le":
        raise ValueError("expected a weak inequality")
    for bit in (False, True):
        a, b, _ = f[bit]
        c, d, _ = g[bit]
        need = d-b+1
        if b > d:
            u = v = 0
        elif a != c:
            u = v = need if a > c else -need
        elif c < 0:
            u, v = 0, need
        else:
            continue
        after = [a*u+b, c*v+d]
        if u > v or after[0] <= after[1]:
            raise ValueError("invalid failed step")
        return dict(before=[u, v], bit=bit, after=after)
    return None


def stronger(op):
    # The grammar only tests the order type of two integers. These three
    # cases describe its entire truth table, including equality.
    def cases(rel):
        return {s for s in (-1, 0, 1) if rel(s, 0)}
    goal = cases(d2proof.RELATIONS[op])
    return [name for name, rel in d2proof.RELATIONS.items() if cases(rel) < goal]


def _search(claim, method):
    """One typed goal in, no stream, source numbers, lookup table or journal."""
    if method not in METHODS:
        raise ValueError("unknown strengthening policy")
    d2proof.validate_claim(claim)
    if "law" not in claim or claim["law"]["body"][0] != "le":
        raise ValueError("expected a weak comparison of two integer word folds")
    packet = d2proof.propose(claim)
    initial = {"induction": "proved", "word": "refuted", "open": "open"}[packet["kind"]]
    row = dict(initial=initial, word=packet.get("word"), step=None,
               candidates=[], selected=None, status=initial)
    if initial != "open" or packet["failed"] != "closure":
        return row, packet

    terms = d2proof.paired(claim["law"])
    op, (l, _), (r, _) = terms
    if method == "guided":
        row["step"] = broken_step(terms)
        if row["step"] is None:
            return row, packet
    for alternative in stronger(op):
        test = d2proof.RELATIONS[alternative]
        if row["step"] and test(*row["step"]["before"]):
            outcome = "state"
        elif not test(l, r):
            outcome = "initial"
        else:
            candidate = deepcopy(claim)
            candidate["law"]["body"][0] = alternative
            proposed = d2proof.propose(candidate)
            outcome = "proved" if proposed["kind"] == "induction" else "not_inductive"
        row["candidates"].append(dict(op=alternative, outcome=outcome))
        if outcome == "proved":
            row.update(selected=alternative, status="proved")
            return row, proposed
    return row, packet


def _certificate(claim, row, packet):
    """Regenerate the target implication and the concrete local failure."""
    if row["selected"] is None:
        if row["status"] == "open":
            return None, []
        source, targets, statuses = d2lean.render([(claim, packet)])
        if statuses != [row["status"]]:
            raise ValueError("direct verdict mismatch")
        return source, targets
    conclusion, source, targets = d2compose.render_weaken(packet)
    if (d2journal.encode(conclusion) != d2journal.encode(claim)
            or packet["claim"]["law"]["body"][0] != row["selected"]):
        raise ValueError("the stronger proof does not discharge this exact goal")
    step = row["step"]
    if step is not None:
        # The step justifies the filter, not the universal theorem. Recheck
        # both updates by kernel reduction against the very same definitions.
        u, v = step["before"]
        x, y = step["after"]
        bit = str(step["bit"]).lower()
        rel = {"eq": "=", "lt": "<"}[row["selected"]]
        source += f"""
namespace D2Trial0

theorem obstruction :
    ({u} : Int) ≤ ({v}) ∧ left ({u}) {bit} = ({x}) ∧ right ({v}) {bit} = ({y}) ∧
    ¬ (({x} : Int) ≤ ({y})) ∧ ¬ (({u} : Int) {rel} ({v})) := by
  decide +kernel

end D2Trial0
"""
        targets.append("D2Trial0.obstruction")
    return source, targets


def _record(path, claim, row, packet):
    """Preserve a standalone run in a fresh D2 journal after selection."""
    d2journal.initialize(path)
    with d2memory.Memory(path) as memory:
        goal = d2proofmemory.checked(
            memory.attempt(claim, title="Original goal", origin="strengthen"), {row["initial"]})
        if row["selected"] is None:
            return
        hypothesis = d2proofmemory.checked(memory.attempt(
            packet["claim"], title="Generated hypothesis", origin="strengthen",
            responds_to=goal["seq"], parents=[goal["seq"]]), {"proved"})
        result = d2proofmemory.checked(memory.weaken(
            hypothesis["seq"], title="Recover original goal", origin="strengthen"), {"proved"})
        if d2journal.encode(result["claim"]) != d2journal.encode(claim):
            raise ValueError("journal proved a different goal")


def solve(claim, method="guided", *, journal=None):
    """Only a successful kernel check can return a proved or refuted result."""
    row, packet = _search(claim, method)
    source, targets = _certificate(claim, row, packet)
    if source is not None:
        d2lean._check_generated(source, targets)
    if journal is not None:
        _record(journal, claim, row, packet)
    return row, source


def _report(plan, *, replay):
    # Slot numbers are for the display. No hidden partner is constructed.
    proposals = d2counterexamples.stream(plan, only="le")
    arms = []
    for method in METHODS:
        rows = []
        for p in proposals:
            if replay:
                row, _ = solve(p["claim"], method)
            else:
                row, _ = _search(p["claim"], method)
            rows.append(dict(seq=p["seq"], **row))
        summary = {s: [r["seq"] for r in rows if r["status"] == s]
                   for s in ("proved", "refuted", "open")}
        candidates = [c for r in rows for c in r["candidates"]]
        summary.update(candidates=len(candidates),
                       attempts=sum(c["outcome"] in ("proved", "not_inductive") for c in candidates))
        arms.append(dict(method=method, rows=rows, summary=summary))
    return dict(format=FORMAT, plan_id=d2journal.digest(plan),
                claims=list(map(d2proofmemory.compact, proposals)), arms=arms)


def run(plan):
    return _report(plan, replay=True)


def verify(plan, report, *, replay=False):
    expected = _report(plan, replay=False)
    if d2journal.encode(report) != d2journal.encode(expected):
        raise ValueError("strengthening report disagrees with isolated goals or failed steps")
    if replay and d2journal.encode(run(plan)) != d2journal.encode(expected):
        raise ValueError("inconsistent strengthening replay")
    return dict(mode="Lean" if replay else "integrity", plan_id=expected["plan_id"],
                goals=len(expected["claims"]),
                proofs={a["method"]: len(a["summary"]["proved"]) for a in expected["arms"]})
