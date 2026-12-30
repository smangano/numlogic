"""D2.3 reuse of direct D2.2 induction proofs on the same finite word.

Weakening changes only < or = to ≤. Transitivity requires matching ordered
definitions and an identical middle fold, including its seed.
"""
from copy import deepcopy

from . import d2lean, d2proof


def _premise(packet, *relations):
    if type(packet) is not dict or packet.get("kind") != "induction":
        raise ValueError("expected a D2.2 induction packet")
    claim = packet.get("claim")
    d2proof.submission(claim, packet)
    law = claim["law"]
    if law["body"][0] not in relations:
        if "lt" in relations:
            raise ValueError("weakening requires a strict word inequality or equality")
        raise ValueError("transitivity requires weak word inequalities")
    return law


def conclusion(left_packet, right_packet):
    """Preview the derived claim. Valid packet shapes are no proof of truth."""
    left, right = _premise(left_packet, "le"), _premise(right_packet, "le")
    if left["defs"] != right["defs"]:
        raise ValueError("transitivity requires identical ordered definitions")
    if left["body"][2] != right["body"][1]:
        raise ValueError("the middle folds must match exactly")
    return deepcopy({"law": {"defs": left["defs"],
                             "body": ["le", left["body"][1], right["body"][2]]}})


def render(left_packet, right_packet):
    """Generate source for comparison with a saved record. No verdict here."""
    claim = conclusion(left_packet, right_packet)
    source, targets, _ = d2lean.render([(p["claim"], p) for p in (left_packet, right_packet)])
    # Both definitions of the middle update must agree definitionally in Lean.
    _, left, right = claim["law"]["body"]
    source += f"""
namespace D2Composition

theorem result (x : Bits) :
    x.foldl D2Trial0.left ({left[2][1]}) ≤ x.foldl D2Trial1.right ({right[2][1]}) :=
  Int.le_trans (D2Trial0.result x) (D2Trial1.result x)

end D2Composition
"""
    targets.append("D2Composition.result")
    return claim, source, targets


def compose(left_packet, right_packet):
    """Replay both premises and prove their transitive consequence in Lean."""
    claim, source, targets = render(left_packet, right_packet)
    d2lean._check_generated(source, targets)
    return claim, source


def weaken_conclusion(packet):
    """Preview the weaker claim with both folds and their seeds unchanged."""
    law = deepcopy(_premise(packet, "lt", "eq"))
    law["body"][0] = "le"
    return {"law": law}


def render_weaken(packet):
    """Generate both the stronger induction and its consequence for replay."""
    claim = weaken_conclusion(packet)
    source, targets, _ = d2lean.render([(packet["claim"], packet)])
    _, left, right = claim["law"]["body"]
    reason = ("Int.le_of_lt (D2Trial0.result x)" if packet["claim"]["law"]["body"][0] == "lt"
              else "by rw [D2Trial0.result x]; exact Int.le_refl _")
    source += f"""
namespace D2Weakening

theorem result (x : Bits) :
    x.foldl D2Trial0.left ({left[2][1]}) ≤ x.foldl D2Trial0.right ({right[2][1]}) :=
  {reason}

end D2Weakening
"""
    targets.append("D2Weakening.result")
    return claim, source, targets


def weaken(packet):
    """Check the direct premise and its weakening together in Lean."""
    claim, source, targets = render_weaken(packet)
    d2lean._check_generated(source, targets)
    return claim, source
