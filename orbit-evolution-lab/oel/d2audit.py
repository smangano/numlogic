"""Check D2 snapshot integrity. Only --replay checks the mathematics in Lean."""

from datetime import datetime
import os
from pathlib import Path
from tempfile import TemporaryDirectory

from . import (d2compose, d2helpers, d2journal, d2lean, d2memory, d2proof,
               d2receipt, d2response, weighted_kernel)

KINDS = {
    "note": ("recorded",), "import": ("rejected", "error"),
    "program": ("saved",), "protect": ("protected",), "release": ("released",),
    "attempt": ("proved", "refuted", "open", "rejected", "error"),
    "composition": ("proved", "rejected", "error"),
    "weakening": ("proved", "rejected", "error"),
}
DERIVATIONS = {"composition": 2, "weakening": 1}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def same(x, y):
    # In Python, 0 == False. In a D2 term, these are different types.
    return d2journal.encode(x) == d2journal.encode(y)


def _inspect(e, prior, replay):
    def before(n):
        require(type(n) is int and 1 <= n <= len(prior), "missing or forward reference")
        return prior[n-1]

    kind, status = e["kind"], e["status"]
    require(all(type(e[k]) is str for k in ("title", "origin", "time", "reason", "partner",
                                            "alias", "name"))
            and e["title"].strip() and e["origin"].strip()
            and (e["failed"] is None or type(e["failed"]) is str)
            and type(e["elapsed_ms"]) is int and e["elapsed_ms"] >= 0, "invalid metadata")
    datetime.strptime(e["time"], "%Y-%m-%dT%H:%M:%SZ")
    require(status in KINDS[kind] and e["language"] == "D2.1", "invalid status or language")
    for trail in ("parents", "uses", "premises"):
        require(type(e[trail]) is list, "invalid links")
        for n in e[trail]:
            before(n)
    program = e["program"]
    expected = [] if program is None else d2helpers.analyze(program)
    require(same(expected, e["helpers"]), "incorrect helper index")
    if e["uses"]:
        require(kind in ("attempt", "program") and len(e["uses"]) == 1, "invalid import")
        installed, helper = d2memory._install(before(e["uses"][0]), e["name"],
                                              e["draft"], e["alias"])
        require(same(program, installed) and helper == e["helper_id"], "incorrect import")
    elif kind == "import":
        (requested,) = e["requested"]
        before(requested)
    else:
        require(e["draft"] is None, "draft without import")
    if kind in ("protect", "release"):
        before(e["target"])
    else:
        require(e["target"] is None, "unexpected review link")

    claim, packet = e["claim"], e["packet"]
    if claim is not None:
        d2proof.validate_claim(claim)
        require(same(program, claim.get("law", claim.get("program"))), "claim mismatch")
    goal = {"protect": "review", "release": "review", "program": "program",
            "import": "program", "note": "note",
            "composition": "word", "weakening": "word",
            "attempt": "word" if claim and "law" in claim else "deadline"}
    require(e["goal"] == goal[kind], "goal mismatch")
    if kind == "attempt":
        require(claim is not None, "missing claim")
    if "response" in e:
        require(kind == "attempt" and type(e["response"]) is dict, "invalid response link")
        earlier = before(e["response"]["seq"])
        require(same(e["response"], d2response.check(earlier, claim)), "incorrect failure response")
    if kind == "program":
        require(program is not None, "missing program")
    if kind != "attempt" and kind not in DERIVATIONS:
        require(claim is None and (kind == "program" or program is None), "unexpected claim or program")
    if kind != "attempt":
        require(packet is None, "unexpected packet")
    if kind in DERIVATIONS:
        require(type(e["requested"]) is list and len(e["requested"]) == DERIVATIONS[kind],
                "wrong number of requested premises")
        for n in e["requested"]:
            before(n)
    if kind not in DERIVATIONS or status != "proved":
        require(not e["premises"], "unearned proof dependency")
    if status not in d2memory.CHECKED:
        require(e["source"] is None and e["checker"] is None and e["witness"] is None,
                "unchecked record carries proof fields")
        if status == "open":
            require(same(packet, d2proof.propose(claim)) and packet["kind"] == "open"
                    and packet["failed"] == e["failed"], "unexpected open obligation")
        return
    require(e["checker"] == weighted_kernel._PIN and e["basis"] == d2memory.basis(),
            "incompatible checker or semantics")
    if kind in DERIVATIONS:
        require(e["premises"] == e["requested"], "premise substitution")
        render = d2compose.render_weaken if kind == "weakening" else d2compose.render
        conclusion, source, targets = render(*(d2memory._direct(before(n)) for n in e["premises"]))
        require(same(conclusion, claim) and e["witness"] is None, "wrong derived claim")
    else:
        source, targets, (verdict,) = d2lean.render([(claim, packet)])
        if e["goal"] == "deadline":
            potential, failed, _ = d2proof.derive(claim)
            require(same(e["potential"], potential) and failed == e["failed"],
                    "incorrect scanner obligation")
        require(status == verdict and same(e["witness"], d2memory._witness(claim, packet)),
                "verdict or witness mismatch")
    require(source == e["source"], "stored proof differs from regenerated source")
    if replay:
        # Only the output of the typed generator enters the Lean workspace.
        d2lean._check_generated(source, targets)


def verify(snapshot, *, replay=False, head=None):
    require(type(snapshot) is dict and snapshot.get("format") == d2journal.FORMAT
            and type(snapshot.get("events")) is list, "expected a D2 memory export")
    if head is not None:
        require(snapshot.get("head") == head, "unexpected history head")
    prior = []
    previous = d2journal.EMPTY
    checked = []
    for n, event in enumerate(snapshot["events"], 1):
        try:
            d2journal.check_id(event, n, previous)
            _inspect(event, prior, replay)
            prior.append(event)
            previous = event["id"]
            if event["status"] in d2memory.CHECKED:
                checked.append(n)
        except (KeyError, TypeError, AttributeError, IndexError, ValueError) as err:
            raise ValueError(f"invalid event #{n}: {err}") from err
    require(snapshot.get("head") == previous, "unexpected history head")
    active = d2memory.protected(prior)
    d2receipt.validate(snapshot)
    return dict(head=previous, events=len(prior), protected=list(active),
                replayed=checked if replay else [], mode="Lean" if replay else "integrity")


def restore(snapshot, path, *, head=None, budget=d2journal.DEFAULT_BYTES):
    """Fork a frozen prefix without trusting its verdicts or executing saved source."""
    path = Path(path)
    if path.exists():
        raise FileExistsError(path)
    report = verify(snapshot, replay=True, head=head)
    with TemporaryDirectory(dir=path.parent) as tmp:
        stage = Path(tmp) / "journal"
        d2journal.initialize(stage, budget)
        with d2memory.Memory(stage) as journal:
            for event in snapshot["events"]:
                record = {k: v for k, v in event.items()
                          if k not in ("id", "seq", "previous", "artifact")}
                restored = journal._append(record)
                require(restored["id"] == event["id"], "restore changed the history")
        # Publish only a complete prefix, and never replace another process's file.
        os.link(stage, path)
    return report
