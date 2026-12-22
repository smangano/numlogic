"""Recover the deterministic part of an M13 slot from the published archive.

Only the last attempt can end partway through a check. Its saved record tells
us where to stop. The caller checks the digest of the entire recovered history
and binds the incoming library to the previous task. CPU times are not inferred.
"""

import random

from discovery_replay import _fixed, _typed
from oel import engine, fixed, weighted_kernel
from oel.generate import Search, canonical
from oel.scanner import table


def restore(request, attempted, tail, *, exported=None):
    """Recompute untimed attempts and optionally check the outgoing library."""
    if type(attempted) is not int or attempted < 0:
        raise ValueError("invalid attempt count")
    if (attempted == 0 and tail is not None) or (attempted and type(tail) is not dict):
        raise ValueError("attempt count and tail disagree")
    rows, method = table(request["data"]), request["method"]
    library = request.get("library", [])
    carries = method in ("Directed", "Inherit")
    if library and not carries:
        raise ValueError("unexpected incoming library")
    if method == "Fixed":
        choices = fixed.schedule()
    else:
        if request.get("work_limit") is not None and attempted > request["work_limit"]:
            raise ValueError("attempt count exceeds work limit")
        seed, audit = request["seed"], request.get("audit")
        search = Search(method, random.Random(seed), library)
        sampler = engine.ProbeAudit(seed, audit) if audit is not None else None
        counts = dict(screened=0, audited=0)

    attempts = []
    with weighted_kernel.worker([]):
        for i in range(attempted):
            last = i == attempted - 1
            raw = tail if last else {}
            late = last and raw.get("verdict") == "timeout"
            if method == "Fixed":
                if late and "checker" not in raw:
                    raise ValueError("missing fixed checker field")
                item = _fixed(rows, choices, raw, late, proofs=True)
            else:
                item = _typed(rows, request["probes"], search, sampler, raw, late,
                              proofs=True, counts=counts)
            won = item.get("verdict") == "verified"
            if late:
                item["verdict"] = "timeout"
            if last:
                if canonical(item) != canonical(tail):
                    raise ValueError("last attempt differs from reconstruction")
            elif won:
                raise ValueError("continued after a verified proof")
            if method != "Fixed" and not late:
                search.feedback(item)
            elif late and won and carries and exported is not None and exported != search.library:
                # The final elapsed-time check can revoke proof credit after
                # a successful in-time feedback commit. Either boundary is
                # possible without the raw phase times. No other edit is valid.
                search.feedback(dict(item, verdict="verified"))
            attempts.append(item)
    if exported is not None and canonical(exported) != canonical(search.library if carries else []):
        raise ValueError("exported library differs from reconstruction")
    return attempts
