"""Hand-authored public controls. No fitting or case lookup in the direct proof."""

from .d216gate import constant


def rows(code):
    return [list(divmod(code // 6**i % 6, 2)) for i in range(6)]


def escape_term(code=None):
    """An explicit let-bound local certificate followed by a proof at seed zero."""
    # A proposer can refer to the table without seeing its numeric ID. The
    # swap control deliberately pins a particular proof to a numeric literal.
    c = constant("D216.code") if code is None else ["nat", code]
    a, b, d = (["nat", i] for i in (2, 1, 0))
    w = ["app", constant("D216.weights"), a, b, d]
    good = ["app", constant("SmallMachineSlow.Increases"), c, w]
    truth = ["app", constant("Eq.refl", 1), constant("Bool"), constant("Bool.true")]
    certificate = ["app", constant("D216.reflect"), c, a, b, d, truth]
    nr = ["app", constant("SmallMachineSlow.Increases.noRepeat"), c, w, ["var", 0], d]
    esc = ["app", constant("SmallMachineSlow.NoRepeat.escapes"), c, d, nr]
    predicate = ["app", constant("SmallMachineSlow.Escapes"), c]
    proof = ["app", constant("Exists.intro", 1), constant("Nat"), predicate, d, esc]
    return ["let", good, certificate, proof]


def examples():
    bit = dict(kind="price", reader="bit", gap=1)
    direct = dict(kind="term", term=escape_term(21566))
    # Each record carries a trusted task separately from the proposal.
    yield "half", "Charge one per bit", 7998, "cycles", bit, "proved"
    yield "ordered", "Size order on halving", 7998, "cycles", dict(kind="price", ordered=4), "proved"
    yield "conflict", "A one-state price fails on 315", 315, "cycles", bit, "miss"
    # M14's public transition table only. Supply no prices or credit rows.
    yield "memory", "Fit the five-state reader", 315, "cycles", dict(
        kind="price", reader=[1, 2, 3, 0, 4, 4, 1, 0, 3, 2], gap=2), "proved"
    yield "strict", "Find a strict increase", 21566, "escape", dict(kind="increase"), "proved"
    yield "direct", "A proof term with a local fact", 21566, "escape", direct, "proved"
    yield "weak", "Prove only a valid scanner", 21566, "escape", dict(
        kind="term", term=constant("D216.valid")), "rejected"
    either = ["app", constant("Or.inr"),
              ["app", constant("SmallMachineBound.Cycles"), ["nat", 21566]],
              constant("D216.Target"), direct["term"]]
    yield "either", "A disjunction instead of a side", 21566, "escape", dict(
        kind="term", term=either), "rejected"
    yield "swap", "Right proof, wrong table", 7998, "escape", direct, "rejected"
    yield "opposite", "Right table, wrong claim", 21566, "cycles", direct, "rejected"
    yield "change", "Replace the requested goal", 315, "cycles", dict(
        bit, goal="escape"), "rejected"
    yield "free", "Unreviewed Lean text", 7998, "cycles", dict(
        kind="lean", source="example : True := by trivial"), "unsupported"
    yield "limit", "Reader beyond the state cap", 315, "cycles", dict(
        bit, reader="scan(lag(lag(bit)))"), "unsupported"
