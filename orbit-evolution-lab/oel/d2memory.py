"""D2.3 persistent definitions, failed obligations and replayable mathematics."""

from datetime import datetime, timezone
from hashlib import sha256
from time import monotonic_ns

from . import d2compose, d2helpers, d2journal, d2lang, d2lean, d2proof, d2response, weighted_kernel

CHECKED = {"proved", "refuted"}
PROTECTION_LIMIT = 12


def basis():
    """Bind checked entries to the definitions of words, ticks and deadlines."""
    return sha256((d2lean.ROOT / "lean/OELCountdown.lean").read_bytes()).hexdigest()


def _item(kind, goal, status, title, origin, parents=()):
    if not all(type(s) is str and s.strip() for s in (title, origin)):
        raise ValueError("title and origin are required")
    return dict(kind=kind, goal=goal, status=status, title=title, origin=origin,
                parents=list(parents), premises=[], uses=[], target=None, partner="",
                reason="", failed=None, name="", helper_id=None, alias="",
                program=None, claim=None, packet=None, source=None, witness=None,
                draft=None, helpers=[], elapsed_ms=0, language="D2.1", checker=None)


def _helper(item, name):
    for h in item["helpers"]:
        if h["name"] == name:
            return h
    raise ValueError(f"no such helper: {name}")


def _install(before, name, draft, alias):
    program = d2helpers.reuse(before["program"], name, draft, alias)
    helper = _helper({"helpers": d2helpers.analyze(program)}, alias)
    if not helper["used"] or helper["id"] != _helper(before, name)["id"]:
        raise ValueError("the imported helper must be reachable from the new expression")
    return program, helper["id"]


def _witness(claim, packet):
    if packet["kind"] == "word":
        return {"word": packet["word"]}
    if packet["kind"] == "witness":
        seed = packet["seed"]
        return {"seed": seed, "orbit": d2proof.orbit(claim["rows"], claim["start"], seed)}
    return None


def _direct(event):
    if (event["kind"], event["goal"], event["status"]) != ("attempt", "word", "proved"):
        raise ValueError("need a proved direct word law")
    if event["checker"] != weighted_kernel._PIN or event["basis"] != basis():
        raise ValueError("incompatible checker or semantics")
    d2proof.submission(event["claim"], event["packet"])
    return event["packet"]


def _review(active, item, target):
    if target["kind"] != "program" or _helper(target, item["name"])["id"] != item["helper_id"]:
        raise ValueError("expected a named helper from a saved program")
    key = item["helper_id"]
    if (type(item["reason"]) is not str or not item["reason"].strip()
            or type(item["partner"]) is not str):
        raise ValueError("a review needs a reason")
    if item["kind"] == "protect":
        if key in active or len(active) >= PROTECTION_LIMIT or not item["partner"].strip():
            raise ValueError("need a new helper, available slot and predicted partner")
        active[key] = item
    else:
        if (key not in active or active[key]["target"] != target["seq"]
                or active[key]["name"] != item["name"] or item["origin"] != "Sal"):
            raise ValueError("only Sal may release the original protected nomination")
        del active[key]


def protected(events):
    active = {}
    for e in events:
        if e["kind"] in ("protect", "release"):
            _review(active, e, events[e["target"]-1])
    return active


class Memory(d2journal.Journal):
    def _finish(self, item, start, guard=None):
        if item["kind"] == "program" or item["program"] is not None:
            item["helpers"] = d2helpers.analyze(item["program"])
        item["elapsed_ms"] = (monotonic_ns() - start) // 1_000_000
        item["time"] = datetime.now(timezone.utc).isoformat(timespec="seconds").replace("+00:00", "Z")
        if item["status"] in CHECKED:
            item["checker"] = weighted_kernel._PIN
            item["basis"] = basis()
        return self._append(item, guard)

    def _program(self, item, draft, use):
        for seq in item["parents"]:
            self.get(seq)
        if use is None:
            return draft
        seq, name, alias = use
        before = self.get(seq)
        if type(name) is not str or type(alias) is not str:
            raise ValueError("expected helper and alias names")
        try:
            program, key = _install(before, name, draft, alias)
        except ValueError as err:
            limit = isinstance(err, d2lang.ResourceLimit)
            item.update(kind="import", goal="program", requested=[seq], draft=draft,
                        name=name, alias=alias, reason=str(err),
                        status="error" if limit else "rejected",
                        failed="resource" if limit else "import")
            return None
        item.update(draft=draft, uses=[seq], name=name, alias=alias, helper_id=key)
        return program

    def note(self, text, *, title, origin, parents=()):
        start = monotonic_ns()
        item = _item("note", "note", "recorded", title, origin, parents)
        for seq in item["parents"]:
            self.get(seq)
        if type(text) is not str or not text.strip():
            raise ValueError("expected a hypothesis or observation")
        item["reason"] = text
        return self._finish(item, start)

    def save(self, program, *, title, origin, parents=(), use=None):
        start = monotonic_ns()
        item = _item("program", "program", "saved", title, origin, parents)
        item["program"] = self._program(item, program, use)
        return self._finish(item, start)

    def attempt(self, claim, *, title, origin, parents=(), use=None, evidence=None,
                responds_to=None):
        """Only the local checker may grant a verified status. Keep failed submissions."""
        start = monotonic_ns()
        if type(claim) is not dict or not ("law" in claim or "program" in claim):
            raise ValueError("expected a D2 claim")
        key = "law" if "law" in claim else "program"
        goal = "word" if key == "law" else "deadline"
        item = _item("attempt", goal, "open", title, origin, parents)
        program = self._program(item, claim[key], use)
        if item["kind"] == "import":
            return self._finish(item, start)
        claim = dict(claim, **{key: program})
        d2proof.validate_claim(claim)
        if responds_to is not None:
            item["response"] = d2response.check(self.get(responds_to), claim)
        item.update(claim=claim, program=program, supplied=evidence is not None, packet=evidence)
        try:
            if goal == "deadline":
                item["potential"], item["failed"], item["reason"] = d2proof.derive(claim)
            if evidence is None:
                item["packet"] = d2proof.propose(claim)
            packet = item["packet"]
            if evidence is None and packet["kind"] == "open":
                item.update(failed=packet["failed"], reason=packet["reason"])
            else:
                source, (status,) = d2lean.replay([(claim, packet)])
                item.update(status=status, source=source, witness=_witness(claim, packet))
        except (d2lang.ResourceLimit, RecursionError) as err:
            item.update(status="error", failed="resource", reason=str(err))
        except ValueError as err:
            item.update(status="rejected", failed="submission", reason=str(err))
        except (RuntimeError, OSError) as err:
            item.update(status="error", failed="checker", reason=str(err))
        return self._finish(item, start)

    def compose(self, left, right, *, title, origin):
        return self._derive("composition", [left, right], title, origin)

    def weaken(self, event, *, title, origin):
        return self._derive("weakening", [event], title, origin)

    def _derive(self, kind, requested, title, origin):
        start = monotonic_ns()
        item = _item(kind, "word", "proved", title, origin)
        item["requested"] = requested
        records = [self.get(n) for n in requested]
        render, reason = {
            "composition": (d2compose.render, "Transitivity of ≤ on integers."),
            "weakening": (d2compose.render_weaken, "The proved comparison implies the weak inequality."),
        }[kind]
        try:
            claim, source, targets = render(*(_direct(e) for e in records))
            item.update(claim=claim, program=claim["law"])
            d2lean._check_generated(source, targets)
            item.update(source=source, premises=requested.copy(), reason=reason)
        except ValueError as err:
            item.update(status="rejected", failed=kind, reason=str(err))
        except (RuntimeError, OSError, RecursionError) as err:
            item.update(status="error", failed="checker", reason=str(err))
        return self._finish(item, start)

    def review(self, action, target, name, *, origin, reason, partner=""):
        start = monotonic_ns()
        if action not in ("protect", "release"):
            raise ValueError("expected protect or release")
        before = self.get(target)
        status = "protected" if action == "protect" else "released"
        item = _item(action, "review", status, f"{action.capitalize()} {name}", origin)
        item.update(name=name, helper_id=_helper(before, name)["id"], reason=reason,
                    target=target, partner=partner)
        # Check the cap and current protection under the write lock.
        def guard():
            _review(protected(self.snapshot()["events"]), item, before)
        return self._finish(item, start, guard)
