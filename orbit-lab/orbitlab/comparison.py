"""Exhaustive bounded comparison of one ordered pair over 2 <= seed < cutoff."""

from dataclasses import dataclass, field
from typing import Optional

from .analysis import DEFAULT_MAX_BITS, Analysis, analyze
from .pairs import describe_pair
from .reports import analysis_report
from .rules import Rule, _natural


@dataclass
class _Sweep:
    rule: Rule
    passed: int = 0
    misses: list = field(default_factory=list)
    unknowns: list = field(default_factory=list)

    def record(self, result: Analysis):
        # Discard long prefixes after each start. Keep all non-pass evidence.
        if result.answer == "yes":
            self.passed += 1
        elif result.answer == "no":
            self.misses.append(analysis_report(self.rule.name, result))
        else:
            self.unknowns.append(analysis_report(self.rule.name, result))

    @property
    def status(self):
        if self.misses:
            return "fail"
        return "unknown" if self.unknowns else "pass"

    def summary(self):
        first = self.misses[0]["seed"] if self.misses else None
        minimum = first
        if first is not None and self.unknowns and int(self.unknowns[0]["seed"]) < int(first):
            minimum = None
        return {
            "rule": self.rule.name, "status": self.status,
            "tested": self.passed + len(self.misses) + len(self.unknowns), "passed": self.passed,
            "first_failure": first, "minimum_failure": minimum,
            "minimum_width": int(minimum).bit_length() if minimum is not None else None,
            "misses": self.misses, "unknowns": self.unknowns,
        }


def _outcome(a, b):
    if "unknown" in (a, b):
        return "inconclusive"
    if a != b:
        return "one_pass"
    return "both_pass" if a == "pass" else "both_fail"


def _hit(baseline, outcome):
    """Eligibility needs two small passes. A split alone is insufficient."""
    if baseline is None:
        return None
    if "fail" in (baseline["parent"], baseline["child"]) or outcome in ("both_pass", "both_fail"):
        return False
    if "inconclusive" in (baseline["outcome"], outcome):
        return None
    return True


def compare(parent: Rule, child: Rule, cutoff: int, deadline: int, *,
            small_cutoff: Optional[int] = None, horizon: Optional[int] = None,
            max_bits: int = DEFAULT_MAX_BITS, max_steps: Optional[int] = None,
            focus_seed: Optional[int] = None) -> dict:
    """Test both rules on every start and return an orbit-lab.comparison.v1 report.

    A supplied small cutoff snapshots the same sweep, with the same budgets.
    The optional focus changes only which two exact prefixes accompany the report.
    """
    if _natural(cutoff, "cutoff") < 3:
        raise ValueError("cutoff must include at least seed 2")
    if small_cutoff is not None and not 3 <= _natural(small_cutoff, "small_cutoff") < cutoff:
        raise ValueError("small cutoff must be at least 3 and smaller than cutoff")
    if focus_seed is not None and not 2 <= _natural(focus_seed, "focus_seed") < cutoff:
        raise ValueError("focus seed must be at least 2 and smaller than cutoff")

    pair = describe_pair(parent, child)
    a, b = _Sweep(parent), _Sweep(child)
    baseline = None
    focus = None
    best = 0
    horizon = deadline if horizon is None else horizon
    for seed in range(2, cutoff):
        left = analyze(parent.step, seed, deadline, horizon=horizon, max_bits=max_bits, max_steps=max_steps)
        right = analyze(child.step, seed, deadline, horizon=horizon, max_bits=max_bits, max_steps=max_steps)
        a.record(left)
        b.record(right)
        if seed + 1 == small_cutoff:
            baseline = {"cutoff": small_cutoff, "parent": a.status, "child": b.status,
                        "outcome": _outcome(a.status, b.status)}

        # Prefer the earliest observed failure, then earliest unknown, then seed 2.
        answers = (left.answer, right.answer)
        priority = 3 if "no" in answers else 2 if "unknown" in answers else 1
        if seed == focus_seed or (focus_seed is None and priority > best):
            best = priority
            focus = (left, right)

    outcome = _outcome(a.status, b.status)
    return {
        "format": "orbit-lab.comparison.v1", "pair": pair,
        "cutoff": cutoff, "deadline": deadline, "horizon": horizon, "max_bits": max_bits,
        "parent": a.summary(), "child": b.summary(), "outcome": outcome,
        "baseline": baseline, "hit": _hit(baseline, outcome),
        "focus": {"parent": analysis_report(parent.name, focus[0], include_trace=True),
                  "child": analysis_report(child.name, focus[1], include_trace=True)},
    }
