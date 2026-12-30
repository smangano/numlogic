"""Check a change of comparison against a specific earlier D2.2 failure."""

from copy import deepcopy

from . import d2journal, d2lang, d2proof


def suggest(previous_event):
    """Choose the first locally successful change, before looking for a proof."""
    if previous_event.get("goal") != "word" or previous_event.get("kind") != "attempt":
        raise ValueError("expected a failed word attempt")
    claim = deepcopy(previous_event["claim"])
    body = claim["law"]["body"]
    original = body[0]
    for alternative in ("eq", "le", "lt"):
        if alternative != original:
            body[0] = alternative
            if check(previous_event, claim)["passed"]:
                return claim
    raise ValueError("no alternative comparison passes this local check")


def check(previous_event, new_claim):
    """Only the relation may change. Passing this test grants no proof status.

    A word tests just one input. A closure response must pass D2.2's initial
    and inductive conditions. The caller checks event order and Lean evidence.
    """
    e = previous_event
    if (type(e) is not dict or type(e.get("seq")) is not int or e["seq"] < 1
            or e.get("kind") != "attempt" or e.get("goal") != "word"
            or e.get("status") not in ("refuted", "open")):
        raise ValueError("expected a prior refuted or open word attempt")
    claim, packet = e.get("claim"), e.get("packet")
    for subject in (claim, new_claim):
        d2proof.validate_claim(subject)
        if "law" not in subject:
            raise ValueError("a response requires two word laws")
    old, new = claim["law"], new_claim["law"]
    if d2journal.encode(e.get("program")) != d2journal.encode(old):
        raise ValueError("the prior program differs from its claim")

    first, second = old["body"][0], new["body"][0]
    if (first not in d2proof.RELATIONS or second not in d2proof.RELATIONS or first == second
            or d2journal.encode(old["defs"]) != d2journal.encode(new["defs"])
            or d2journal.encode(old["body"][1:]) != d2journal.encode(new["body"][1:])):
        raise ValueError("change only the comparison on the same two folds")
    link = {"seq": e["seq"], "from": first, "to": second}
    if e["status"] == "open":
        if (e.get("failed") != "closure" or e.get("witness") is not None
                or type(packet) is not dict or packet.get("failed") != "closure"
                or d2journal.encode(packet) != d2journal.encode(d2proof.propose(claim))):
            raise ValueError("expected a reproducible open closure obligation")
        return dict(link, kind="closure", passed=d2proof.propose(new_claim)["kind"] == "induction")

    verdict, _ = d2proof.submission(claim, packet)
    if (verdict != "refuted" or e.get("failed") is not None
            or d2journal.encode(e.get("witness")) != d2journal.encode({"word": packet["word"]})):
        raise ValueError("expected a matching word witness")
    word = packet["word"][:]
    left, right = (d2lang.evaluate({"defs": old["defs"], "body": fold}, word)
                   for fold in old["body"][1:])
    if d2proof.RELATIONS[first](left, right):
        raise ValueError("the supplied word does not refute the original claim")
    return dict(link, kind="word", word=word, left=left, right=right,
                passed=d2proof.RELATIONS[second](left, right))
