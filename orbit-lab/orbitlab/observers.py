"""Blind observations of two deterministic machines on a fixed set of starts.

The caller owns the machines and charges the queries. The scorer receives
only an opaque handle, the grant and the two arrays of exact states.
"""

from collections import Counter
from dataclasses import dataclass
from functools import lru_cache
import re
from typing import Literal


Histories = tuple[tuple[int, ...], ...]


def _check_case(case_id):
    if type(case_id) is not str or not re.fullmatch("[0-9a-f]{16}", case_id):
        raise ValueError("case_id must be 16 lowercase hex digits")


def _sequence(values, name):
    if type(values) not in (tuple, list):
        raise ValueError(f"{name} must be a plain list or tuple")
    return tuple(values)


@dataclass(frozen=True)
class Budget:
    """Both members must use these exact starts and ticks 0 through ticks."""

    __slots__ = ("access", "starts", "small_cutoff", "cutoff", "ticks")
    access: Literal["small", "probes"]
    starts: tuple[int, ...]
    small_cutoff: int
    cutoff: int
    ticks: int

    def __post_init__(self):
        if type(self.access) is not str or self.access not in ("small", "probes"):
            raise ValueError("blind access must be small or probes")
        if (type(self.small_cutoff) is not int or type(self.cutoff) is not int
                or not 2 < self.small_cutoff < self.cutoff):
            raise ValueError("expected integer bounds 2 < small_cutoff < cutoff")
        if type(self.ticks) is not int or self.ticks < 1:
            raise ValueError("at least one tick is required for input-bit sensitivity")
        lo, hi = (2, self.small_cutoff) if self.access == "small" else (self.small_cutoff, self.cutoff)
        starts = _sequence(self.starts, "starts")
        if not starts or any(type(x) is not int or not lo <= x < hi for x in starts):
            raise ValueError(f"{self.access} starts must be integers in [{lo}, {hi})")
        if len(set(starts)) != len(starts):
            raise ValueError("starts must be distinct")
        object.__setattr__(self, "starts", starts)

    def authorize(self, starts, ticks):
        """Check the entire request before the caller queries either machine."""
        requested = _sequence(starts, "requested starts")
        if any(type(x) is not int for x in requested) or requested != self.starts:
            raise ValueError("request must use exactly the authorized starts in order")
        if type(ticks) is not int or ticks != self.ticks:
            raise ValueError("request must use exactly the authorized tick count")


def _histories(budget, histories):
    if type(budget) is not Budget:
        raise ValueError("expected an observation budget")
    traces = _sequence(histories, "histories")
    if len(traces) != len(budget.starts):
        raise ValueError("expected one history per authorized start")
    rows = []
    for seed, trace in zip(budget.starts, traces):
        states = _sequence(trace, "states")
        if len(states) != budget.ticks + 1:
            raise ValueError("expected every state from tick zero through the authorized horizon")
        for state in states:
            if type(state) is not int or state < 0:
                raise ValueError("states must be nonnegative integers")
        if states[0] != seed:
            raise ValueError("tick zero must match the authorized start in order")
        rows.append(states)
    return tuple(rows)


@dataclass(frozen=True)
class Transcript:
    """No machine, file, side name, lineage or outcome crosses this boundary."""

    __slots__ = ("case_id", "budget", "histories")
    case_id: str
    budget: Budget
    histories: tuple[Histories, Histories]

    def __post_init__(self):
        _check_case(self.case_id)
        pair = _sequence(self.histories, "histories")
        if len(pair) != 2:
            raise ValueError("expected two sets of histories")
        object.__setattr__(self, "histories", tuple(_histories(self.budget, side) for side in pair))


@lru_cache(maxsize=32)
def _flip_edges(starts):
    # Clear one set bit at a time. Each unordered pair is visited just once,
    # from the member with that bit set. No extra seeds are queried.
    indices = {x: i for i, x in enumerate(starts)}
    edges = []
    for i, x in enumerate(starts):
        bits = x
        while bits:
            j = indices.get(x ^ (bits & -bits))
            if j is not None:
                edges.append((i, j))
            bits &= bits - 1
    return tuple(edges)


def _summarize(budget, rows):
    descents = total = latest = 0
    for states in rows:
        for t, value in enumerate(states):
            if value < states[0]:
                descents += 1
                total += t
                latest = max(latest, t)
                break

    # For deterministic dynamics, a synchronous meeting by tick D is
    # equivalent to equality at D. Each terminal bucket contributes n choose 2.
    size = Counter(states[-1] for states in rows)
    edges = _flip_edges(budget.starts)
    return {
        "descents": descents, "descent_sum": total,
        "max_descent": latest if descents == len(rows) else budget.ticks + 1,
        "peak_bits": max(map(max, rows)).bit_length(),
        "repeats": sum(len(set(states)) < len(states) for states in rows),
        "merges": sum(n * (n - 1) // 2 for n in size.values()),
        "flip_pairs": len(edges),
        "flip_changes": sum(rows[i][1] != rows[j][1] for i, j in edges),
    }


def summarize(budget: Budget, histories: Histories) -> dict:
    """Summarize one member. Full histories include states after first events."""
    return _summarize(budget, _histories(budget, histories))


def score(transcript: Transcript) -> dict:
    """Rank a pair from its numerical histories, independent of case and side IDs."""
    if type(transcript) is not Transcript:
        raise ValueError("expected a blind transcript")
    budget = transcript.budget
    a, b = (_summarize(budget, rows) for rows in transcript.histories)
    if budget.access == "small":
        points = abs(a["max_descent"] - b["max_descent"])
        flagged = None
    else:
        n = len(budget.starts)
        flagged = (a["descents"] == n) != (b["descents"] == n)
        # A split takes precedence over any possible difference in miss counts.
        points = (n + 1) * flagged + abs(a["descents"] - b["descents"])
    return {"score": points, "flagged": flagged, "summaries": [a, b]}
