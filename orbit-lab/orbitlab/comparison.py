"""Exhaustive bounded comparison of one ordered pair over 2 <= seed < cutoff."""

from dataclasses import dataclass, field
from typing import Optional

from .analysis import DEFAULT_MAX_BITS, Analysis, _validate_limits, analyze
from .pairs import describe_pair
from .reports import analysis_report
from .rules import Rule, _natural


@dataclass
class _Sweep:
    rule: Rule
    evidence_limit: Optional[int]
    passed: int = 0
    miss_count: int = 0
    unknown_count: int = 0
    misses: list = field(default_factory=list)
    unknowns: list = field(default_factory=list)

    def record(self, result: Analysis):
        answer = result.answer
        if answer == "yes":
            self.passed += 1
            return
        if answer == "no":
            self.miss_count += 1
            evidence = self.misses
        else:
            self.unknown_count += 1
            evidence = self.unknowns
        # Cap each list independently before constructing the evidence record.
        if self.evidence_limit is None or len(evidence) < self.evidence_limit:
            evidence.append(analysis_report(self.rule.name, result))

    @property
    def status(self):
        if self.miss_count:
            return "fail"
        return "unknown" if self.unknown_count else "pass"

    def summary(self):
        # A positive limit always retains the earliest miss and earliest unknown.
        first = self.misses[0]["seed"] if self.misses else None
        minimum = first
        if first is not None and self.unknowns and int(self.unknowns[0]["seed"]) < int(first):
            minimum = None
        return {
            "rule": self.rule.name, "status": self.status,
            "tested": self.passed + self.miss_count + self.unknown_count, "passed": self.passed,
            "miss_count": self.miss_count, "unknown_count": self.unknown_count,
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


def _check_sweep(cutoff, deadline, small_cutoff, horizon, max_bits, max_steps, focus_seed):
    """Validate before evaluating a rule or creating a database."""
    if _natural(cutoff, "cutoff") < 3:
        raise ValueError("cutoff must include at least seed 2")
    if small_cutoff is not None and not 3 <= _natural(small_cutoff, "small_cutoff") < cutoff:
        raise ValueError("small cutoff must be at least 3 and smaller than cutoff")
    if focus_seed is not None and not 2 <= _natural(focus_seed, "focus_seed") < cutoff:
        raise ValueError("focus seed must be at least 2 and smaller than cutoff")
    horizon = _validate_limits(deadline, horizon, max_bits, max_steps)
    if max_steps is not None and horizon > max_steps:
        raise ValueError("comparison horizon exceeds max_steps. Reduce the horizon or raise --max-steps.")
    return horizon


def compare(parent: Rule, child: Rule, cutoff: int, deadline: int, *,
            small_cutoff: Optional[int] = None, horizon: Optional[int] = None,
            max_bits: int = DEFAULT_MAX_BITS, max_steps: Optional[int] = None,
            focus_seed: Optional[int] = None, evidence_limit: Optional[int] = None) -> dict:
    """Test every start. A supplied step limit must cover the entire horizon.

    A supplied small cutoff snapshots the same sweep, with the same budgets.
    The optional focus changes only which two exact prefixes accompany the report.
    A positive evidence_limit requests a summary with the first N misses and
    first N unknowns per side. Counts and decisions still cover the entire range.
    """
    if evidence_limit is not None and _natural(evidence_limit, "evidence_limit") == 0:
        raise ValueError("evidence_limit must be positive")
    horizon = _check_sweep(cutoff, deadline, small_cutoff, horizon, max_bits, max_steps, focus_seed)

    pair = describe_pair(parent, child)
    a, b = _Sweep(parent, evidence_limit), _Sweep(child, evidence_limit)
    baseline = None
    focus = None
    best = 0
    # The historical one-step check starts at zero. The descent test starts at
    # two. Only these first two inputs need calls outside the observed traces.
    same_values_below = 0
    first_different_input = None
    if horizon:
        for y in (0, 1):
            if parent.step(y) != child.step(y):
                first_different_input = str(y)
                break
            same_values_below += 1

    for seed in range(2, cutoff):
        left = analyze(parent.step, seed, deadline, horizon=horizon, max_bits=max_bits, max_steps=max_steps)
        right = analyze(child.step, seed, deadline, horizon=horizon, max_bits=max_bits, max_steps=max_steps)
        if seed == same_values_below and left.ticks and right.ticks:
            if left.states[1] == right.states[1]:
                same_values_below += 1
            else:
                first_different_input = str(seed)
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
        "format": ("orbit-lab.comparison.v1" if evidence_limit is None
                   else "orbit-lab.comparison-summary.v1"),
        "pair": pair, "evidence_limit": evidence_limit,
        "same_values_below": same_values_below, "first_different_input": first_different_input,
        "cutoff": cutoff, "deadline": deadline, "horizon": horizon, "max_bits": max_bits,
        "parent": a.summary(), "child": b.summary(), "outcome": outcome,
        "baseline": baseline, "hit": _hit(baseline, outcome),
        "focus": {"parent": analysis_report(parent.name, focus[0], include_trace=True),
                  "child": analysis_report(child.name, focus[1], include_trace=True)},
    }
