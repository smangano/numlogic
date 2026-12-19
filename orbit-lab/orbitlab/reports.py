"""Exact, JSON-ready summaries used by single runs and pair comparisons."""

import json
from decimal import Decimal

from .analysis import Analysis, Repetition


TRACE_FORMAT = "orbit-lab.trace.v1"


def exact_json(value, *, compact=False, sort_keys=False) -> str:
    """Keep M01 literals as JSON numbers even beyond Python's int/string limit."""
    comma, colon = (",", ":") if compact else (", ", ": ")
    try:
        return json.dumps(value, separators=(comma, colon), sort_keys=sort_keys)
    except ValueError:
        # Reports and rule trees are acyclic, with string keys. Convert wide
        # integers locally without disabling the process-wide safety limit.
        def encode(node):
            if type(node) is int:
                return str(Decimal(node))
            if isinstance(node, list):
                return "[" + comma.join(map(encode, node)) + "]"
            if isinstance(node, dict):
                keys = sorted(node) if sort_keys else node
                fields = (json.dumps(k) + colon + encode(node[k]) for k in keys)
                return "{" + comma.join(fields) + "}"
            return json.dumps(node)

        return encode(value)


def analysis_report(name: str, result: Analysis, include_trace: bool = False) -> dict:
    event = result.witness
    witness = None
    if event is not None:
        witness = {"kind": result.stop_reason, "tick": event.tick, "value": str(Decimal(event.value))}
        if isinstance(event, Repetition):
            witness.update(entry_tick=event.entry_tick, period=event.period)

    report = {
        "format": "orbit-lab.analysis.v1", "rule": name,
        "seed": str(Decimal(result.seed)),
        "deadline": result.deadline, "horizon": result.horizon, "max_bits": result.max_bits,
        "answer": result.answer, "witness": witness, "stop_reason": result.stop_reason,
        "ticks": result.ticks, "last_state": str(Decimal(result.last_state)),
    }
    if include_trace:
        report["trace"] = {
            "format": TRACE_FORMAT, "rule": name,
            "states": [str(Decimal(state)) for state in result.states],
        }
    return report
