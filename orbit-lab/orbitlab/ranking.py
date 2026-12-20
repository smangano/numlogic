"""Source-only scoring, blind ranking, and a separate join with known labels."""

from collections import defaultdict
from random import Random
import re

from .pairs import replay_edit
from .rules import Expr, Rule, _OPS, _natural


RANDOM_SEED = 121901
TIE_SEED = 121902
_SCORES = ("small", "probes", "source")
METHODS = (*_SCORES, "random")


def _fold(expr: Expr) -> tuple[bool, int]:
    """Return (constant, value) or (False, largest maximal constant block).

    This follows feedback_survivors.max_const at c60230b. A wholly constant
    subtree contributes only its final value, even if an operand was larger.
    """
    if expr == "x":
        return False, 0
    if isinstance(expr, int):
        return True, expr
    op, left, right = expr
    fixed_a, a = _fold(left)
    fixed_b, b = _fold(right)
    if op == "parity":
        # The original source has the test x & 1 and two branch expressions.
        return False, max(1, a, b)
    if fixed_a and fixed_b:
        return True, _OPS[op](a, b)
    return False, max(a, b)


def source_score(parent: Rule, child: Rule, edit: dict, small_cutoff: int) -> int:
    """Flag exactly one tree containing a folded constant at least the cutoff."""
    if _natural(small_cutoff, "small cutoff") < 1:
        raise ValueError("small cutoff must be positive")
    if replay_edit(parent, edit, "edited").expr != child.expr:
        raise ValueError("edit does not produce the supplied child")
    a = _fold(parent.expr)[1]
    b = _fold(child.expr)[1]
    return int((a >= small_cutoff) != (b >= small_cutoff))


def rank_scores(scores: dict[str, dict[str, int]]) -> dict[str, dict[str, int]]:
    """Rank all cases before joining any labels. First place is rank one."""
    for case, values in scores.items():
        if type(case) is not str or not re.fullmatch("[0-9a-f]{16}", case):
            raise ValueError("expected a blind case ID")
        if type(values) is not dict or values.keys() != set(_SCORES):
            raise ValueError("provide exactly the small, probes and source scores")
        for name in _SCORES:
            _natural(values[name], name)
        if values["source"] > 1:
            raise ValueError("source score must be 0 or 1")

    # Canonicalize before shuffling. Stable sorts then resolve all ties in
    # the same order, independent of both the random control and input order.
    control = sorted(scores)
    ties = control.copy()
    Random(RANDOM_SEED).shuffle(control)
    Random(TIE_SEED).shuffle(ties)
    ranks = {case: {"random": i} for i, case in enumerate(control, 1)}
    for name in _SCORES:
        order = sorted(ties, key=lambda case: scores[case][name], reverse=True)
        for i, case in enumerate(order, 1):
            ranks[case][name] = i
    return ranks


def _group(rows, top):
    n = min(top, len(rows))
    top_hits = {}
    for name in METHODS:
        selected = sorted(rows, key=lambda row: row["ranks"][name])[:n]
        top_hits[name] = sum(row["hit"] for row in selected)
    return {
        "pairs": len(rows), "hits": sum(row["hit"] for row in rows),
        "top": n, "top_hits": top_hits,
        "probe_hits": sum(row["hit"] for row in rows if row["probe_flag"]),
        "probe_false_positives": sum(not row["hit"] for row in rows if row["probe_flag"]),
        "source_hits": sum(row["hit"] for row in rows if row["scores"]["source"]),
        "source_false_positives": sum(not row["hit"] for row in rows if row["scores"]["source"]),
    }


def aggregate(cases: list[dict], top: int = 20) -> dict:
    """Evaluate frozen ranks overall and within edit kinds and M03 families.

    Take the first min(top, group size) cases in each group's restriction of
    the global order. The hit and false-positive flag counts use the whole group.
    """
    _natural(top, "top")
    if len({row["id"] for row in cases}) != len(cases):
        raise ValueError("duplicate case ID")
    for name in METHODS:
        ranks = [_natural(row["ranks"][name], "rank") for row in cases]
        if sorted(ranks) != list(range(1, len(cases) + 1)):
            raise ValueError("each method must rank the same complete pool")
    by_edit = defaultdict(list)
    by_family = defaultdict(list)
    for row in cases:
        if type(row["hit"]) is not bool or type(row["probe_flag"]) is not bool:
            raise ValueError("expected boolean hit and probe flag")
        by_edit[row["edit_kind"]].append(row)
        by_family[row["family_id"]].append(row)
    return {
        "overall": _group(cases, top),
        "by_edit": {key: _group(by_edit[key], top) for key in sorted(by_edit)},
        "by_family": {key: _group(by_family[key], top) for key in sorted(by_family)},
    }
