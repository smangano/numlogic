"""Optional offline report of a D2 Lean replay.

A receipt records a claim about a particular export. It cannot authenticate the
writer, the date or the run. Only a fresh replay checks the mathematics.
"""
from copy import deepcopy
from datetime import datetime, timezone

from . import d2journal, d2memory, weighted_kernel

FORMAT = "oel.d2.replay.v1"


def _receipt(snapshot, stamp):
    return dict(format=FORMAT, head=snapshot["head"], time=stamp,
                checker=weighted_kernel._PIN, basis=d2memory.basis(),
                events=[dict(seq=e["seq"], id=e["id"], status=e["status"])
                        for e in snapshot["events"] if e["status"] in d2memory.CHECKED])


def validate(snapshot):
    """Check the optional report against the journal. Never issue a verdict."""
    if "replay" not in snapshot:
        return
    receipt = snapshot["replay"]
    if type(receipt) is not dict or type(receipt.get("time")) is not str:
        raise ValueError("invalid replay receipt")
    stamp = receipt["time"]
    try:
        instant = datetime.strptime(stamp, "%Y-%m-%dT%H:%M:%SZ")
    except ValueError as err:
        raise ValueError("invalid replay receipt date") from err
    if instant.isoformat(timespec="seconds") + "Z" != stamp:
        raise ValueError("expected a UTC replay receipt date")
    # Match the full ordered list. In particular, JSON true cannot stand for 1.
    if d2journal.encode(receipt) != d2journal.encode(_receipt(snapshot, stamp)):
        raise ValueError("replay receipt does not match this export")


def replayed_copy(snapshot, *, head=None):
    """Bind a new receipt to a fresh replay without changing the event chain."""
    from . import d2audit

    result = deepcopy(snapshot)
    report = d2audit.verify(result, replay=True, head=head)
    stamp = datetime.now(timezone.utc).isoformat(timespec="seconds").replace("+00:00", "Z")
    receipt = _receipt(result, stamp)
    if (report["mode"] != "Lean" or report["head"] != receipt["head"]
            or report["replayed"] != [e["seq"] for e in receipt["events"]]):
        raise RuntimeError("incomplete Lean replay")
    result["replay"] = receipt
    return result
