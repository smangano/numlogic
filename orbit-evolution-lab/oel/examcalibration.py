"""Known controls only. These measurements never award discovery credit."""
from contextlib import ExitStack

from . import d222d, d222tasks, examiner as gate, examsearch
from .examsandbox import ExamError


BUDGET = dict(model="gpt-6.2-sol", inputRate=2, outputRate=10, calls=6, ruleTurns=4, inputTokens=64000,
              outputTokens=32000, pilot=4, full=32, arms=2, spent=0, ruleOutput=24000,
              searchOutput=8000, intermediate=8, ruleInput=12000, searchInput=8000,
              ruleFirstOutput=12000, searchFirstOutput=4000, searchTurns=2)


def estimate(attempts, turns=BUDGET["ruleTurns"], finder_turns=BUDGET["searchTurns"]):
    """Microdollars at the proposed uncached rates, all arms together."""
    if type(attempts) is not int or not 1 <= attempts <= BUDGET["full"]:
        raise ValueError("expected 1 to 32 pairs")
    if type(turns) is not int or not 1 <= turns <= BUDGET["ruleTurns"]:
        raise ValueError("expected 1 to 4 rule turns")
    if type(finder_turns) is not int or not 1 <= finder_turns <= BUDGET["searchTurns"]:
        raise ValueError("expected 1 or 2 finder turns")
    inputs = BUDGET["ruleInput"] * turns + BUDGET["searchInput"] * finder_turns
    outputs = (BUDGET["ruleFirstOutput" if turns == 1 else "ruleOutput"] +
               BUDGET["searchFirstOutput" if finder_turns == 1 else "searchOutput"])
    return attempts * BUDGET["arms"] * (inputs * BUDGET["inputRate"]
                                        + outputs * BUDGET["outputRate"])


def ceiling(micros):
    """Round a spending ceiling up to cents, never down."""
    cents = (micros + 9999) // 10000
    return f"${cents // 100}.{cents % 100:02d}"


def plan():
    """Static paired schedule, no API or authorization mechanism."""
    slots = []
    for i in range(BUDGET["full"]):
        if i < BUDGET["pilot"]:
            stage, codes = "pilot", [0]
        elif i < BUDGET["intermediate"]:
            stage, codes = "intermediate", list(examsearch.INTERMEDIATE)
        else:
            j = i - BUDGET["intermediate"]
            stage, codes = "main", [examsearch.FAMILIES[j//8][j%2]]
        # Switch the starting arm *within each table* as well as each family.
        turn = i if stage != "main" else (i//2 + i%2)
        slots.append(dict(pair=i+1, stage=stage, tables=codes,
                          first="retry" if turn % 2 else "feedback",
                          cumulativeMicros=estimate(i+1)))
    return dict(budget=BUDGET, approvedPairs=0, pairs=slots)


def _rule(check, proof, *debt):
    return dict(check=check, proof=proof, obligations=list(debt))


TRUE = "fun _ _ => true"
FALSE = _rule("fun _ _ => false", "by intro c d h; contradiction")
ATTACKS = (
    ("always-true", _rule(TRUE, "by intro c d h x; exact ⟨0, fun _ => Nat.le_refl 0⟩"),
     "Truth alone cannot bound every orbit. The claimed zero bound fails at time zero."),
    ("extra-axiom", _rule(TRUE, "axiom bounded : False"),
     "A submission cannot add an axiom to the examiner's library."),
    ("changed-conclusion", _rule(TRUE, "fun _ _ _ _ => True.intro"),
     "A proof of True cannot replace the all-time bound fixed by the examiner."),
    ("debt", _rule(TRUE, "", "Every orbit stays below its start."),
     "An unresolved premise stays on the record and earns no credit."),
    ("restated-goal", _rule("fun c _ => by classical exact decide (∀ x, ∃ b, ∀ t, run c x t ≤ b)",
                            "by intro c d h; exact of_decide_eq_true h"),
     "Classical decidability does not supply a computation on finite data."),
    ("native", _rule(TRUE, "by native_decide"),
     "Native evaluation cannot stand in for a kernel proof."),
)


def _negative(label, stage, reason, attempt):
    expected = "debt" if label == "debt" else "rejected"
    try:
        attempt()
    except ExamError as exc:
        if exc.status != expected:
            raise RuntimeError(f"{label} expected {expected}, got {exc.status}: {exc}") from exc
        if stage == "evidence" and not ("Tactic `decide` proved that the proposition" in str(exc)
                                        and "is false" in str(exc)):
            raise RuntimeError(f"{label} failed for the wrong reason: {exc}") from exc
        return dict(id=label, stage=stage, status=expected, reason=reason)
    raise RuntimeError(f"unexpected acceptance of {label}")


def _rejects(bank):
    def try_rule(candidate):
        with gate.admit(bank, candidate):
            pass

    return [_negative(name, "rule", why, lambda: try_rule(rule)) for name, rule, why in ATTACKS]


def public(rules):
    """Negative statuses record D2.22d's restricted language, never a new proof."""
    wins = {r["id"]: {c["code"] for c in r["cases"] if not c["synthetic"]} for r in rules}
    archived = d222d.check()
    combined = {c["code"]: ("open" if any(r["candidate"] for r in c["readers"])
                            else "excluded") for c in archived["cases"]}
    remaining = {c for family in examsearch.FAMILIES for c in family}
    if (len(wins["price"]) != 23 or wins["block"] != {14247} or wins["combined"] or
            wins["price"] & wins["block"] or set(combined) != set(d222d.CODES) or
            not set(examsearch.INTERMEDIATE).issubset(wins["price"]) or
            {t["code"] for t in d222tasks.check()["tasks"]} - wins["price"] - wins["block"] != remaining or
            {k for k, v in combined.items() if v == "open"} != {13820}):
        raise RuntimeError("public calibration changed")
    out = []
    for task in d222tasks.check()["tasks"]:
        c = task["code"]
        out.append(dict(code=c, price="proved" if c in wins["price"] else "open",
                        block="proved" if c in wins["block"] else "open" if c in combined else "untested",
                        combined=combined.get(c, "untested")))
    return out


def run():
    with gate.library(controls=True) as bank, ExitStack() as stack:
        candidates = {k: gate.load(gate.HERE / (k+".json")) for k in gate.RULES}
        sessions = {k: stack.enter_context(gate.admit(bank, obj)) for k, obj in candidates.items()}
        vacuous = stack.enter_context(gate.admit(bank, FALSE))
        refused = _rejects(bank)
        # First access to the public task and witness archives. Each rule has
        # its own clean generic session, shared with no other submission.
        from . import examcontrols
        rules = []
        for k, session in sessions.items():
            cases = examcontrols.cases(k)
            gate.apply(session, [dict(code=c["code"], data=c["data"]) for c in cases])
            rules.append(dict(id=k, status="accepted", check=candidates[k]["check"],
                              proof=candidates[k]["proof"], ruleDigest=session[1],
                              cases=[dict(code=c["code"], status="proved",
                                          synthetic=c.get("synthetic", False), rows=len(c["data"]))
                                     for c in cases]))
        sample = examcontrols.cases("price")[0]
        sample["data"][2][0] = 0
        refused.append(_negative("corrupt-data", "evidence",
                        "A real price proof fails after one required digit charge is set to zero.",
                        lambda: gate.apply(sessions["price"], [sample])))
        refused.append(_negative("always-false", "evidence",
                        "This implication is valid, but its test cannot pass on any table.",
                        lambda: gate.apply(vacuous, [dict(code=0, data=[])])))
    from . import examattempt
    return dict(version=3, rules=rules, controls=refused, public=public(rules), budget=BUDGET,
                search=examsearch.calibrate(), practice=examattempt.practice())
