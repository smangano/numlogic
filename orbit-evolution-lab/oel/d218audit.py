"""Measure proof-term dependencies and local arithmetic replacements after replay."""

from pathlib import Path

_AUDIT = Path(__file__).resolve().parents[1] / "lean" / "D218Audit.lean"


def audit(compile_module, trace):
    """Call only after the trusted verifier has checked D217Checked.

    The trace supplies the expected names, kinds, and order, never Lean source
    or claimed references. A missing or inconsistent report is a tool failure.
    """
    output = compile_module("D218Audit", _AUDIT.read_bytes())
    expected = {"u_" + d["name"]: d["kind"] for d in trace
                if d["kind"] in ("def", "lemma")}
    statuses = {}
    for line in output.splitlines():
        parts = line.split(" ")
        if len(parts) != 3 or parts[0] != "D218":
            raise RuntimeError("unexpected dependency report")
        _, key, status = parts
        if key not in expected or key in statuses:
            raise RuntimeError("unexpected dependency name")
        valid = ("definition",) if expected[key] == "def" else ("proved", "miss", "resource")
        if status != "unused" and status not in valid:
            raise RuntimeError("unexpected replacement result")
        statuses[key] = status
    if statuses.keys() != expected.keys():
        raise RuntimeError("missing dependency result")
    used = [key for key in expected if statuses[key] != "unused"]
    return dict(dependencies=[key[2:] for key in used],
                replacements={key[2:]: statuses[key] for key in used if expected[key] == "lemma"})
