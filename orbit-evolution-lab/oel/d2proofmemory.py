"""Three chronological proof policies on the unchanged D2.3 proposal stream."""
from pathlib import Path
from tempfile import TemporaryDirectory

from . import d2compose, d2counterexamples, d2journal, d2lean, d2memory, d2proof

FORMAT = "oel.d2.proof-memory.v1"
METHODS = ("direct", "lookup", "revisit")


def compact(p):
    return {k: p[k] for k in ("seq", "pair", "left", "right", "op")}


def checked(event, statuses):
    if event["status"] not in statuses:
        raise ValueError(f"unexpected journal result: {event['status']} {event['reason']}")
    return event


def _row(seq, initial, word):
    return dict(seq=seq, initial=initial, word=word, source=None,
                closed=seq if initial == "proved" else None)


def _arm(method, rows):
    def ids(condition):
        return [r["seq"] for r in rows if condition(r)]
    summary = dict(direct=ids(lambda r: r["initial"] == "proved"),
                   derived=ids(lambda r: r["source"] is not None),
                   proved=ids(lambda r: r["closed"] is not None),
                   refuted=ids(lambda r: r["initial"] == "refuted"),
                   open=ids(lambda r: r["initial"] == "open" and r["closed"] is None))
    return dict(method=method, rows=rows, summary=summary)


def _policy(method, proposals, journal, progress=None):
    """Only events that have landed in this journal can discharge obligations."""
    known, pending, rows = {}, {}, []

    def discharge(goal, premise, now):
        # Journal events include derivations, so event numbers can differ
        # from the proposal numbers used for matching the three timelines.
        row, subject = goal
        source_seq, event_id = premise
        result = checked(journal.weaken(event_id, title=f"Close proposal {row['seq']}",
                                        origin=method), {"proved"})
        if (result["premises"] != [event_id] or
                d2journal.encode(result["claim"]) != d2journal.encode(subject)):
            raise ValueError("the weakening does not prove the queued claim")
        row.update(source=source_seq, closed=now)

    for p in proposals:
        i, claim = p["seq"], p["claim"]
        e = checked(journal.attempt(claim, title=f"Proposal {i}", origin=method),
                    {"proved", "open", "refuted"})
        row = _row(i, e["status"], e["packet"].get("word"))
        rows.append(row)
        if method != "direct":
            if e["status"] == "proved" and p["op"] == "lt":
                key = d2journal.encode(d2compose.weaken_conclusion(e["packet"]))
                known[key] = (i, e["seq"])
                for goal in pending.pop(key, ()):
                    discharge(goal, known[key], i)
            elif e["status"] == "open" and p["op"] == "le":
                key = d2journal.encode(claim)
                if key in known:
                    discharge((row, claim), known[key], i)
                elif method == "revisit":
                    pending.setdefault(key, []).append((row, claim))
        if progress:
            progress(method, i)
    return _arm(method, rows)


def run(plan, directory=None, progress=None):
    """Use a separate new SQLite journal for each arm. Never resume old data."""
    if directory is None:
        with TemporaryDirectory() as name:
            return run(plan, name, progress)
    root = Path(directory)
    root.mkdir(parents=True, exist_ok=True)
    proposals = d2counterexamples.stream(plan)
    arms = []
    for method in METHODS:
        path = root / (method + ".sqlite")
        d2journal.initialize(path)
        with d2memory.Memory(path) as journal:
            arms.append(_policy(method, iter(proposals), journal, progress))
    report = dict(format=FORMAT, plan_id=d2journal.digest(plan),
                  claims=list(map(compact, proposals)), arms=arms)
    verify(plan, report)
    return report


def replay_direct(requests):
    for start in range(0, len(requests), 16):
        batch = requests[start:start+16]
        expected = ["refuted" if packet["kind"] == "word" else "proved" for _, packet in batch]
        if d2lean.replay(batch)[1] != expected:
            raise ValueError("Lean disagrees with the direct verdicts")
    return len(requests)


def verify(plan, report, *, replay=False):
    """Independent offline join on exact programs. No queue or journal access."""
    proposals = d2counterexamples.stream(plan)
    packets = [d2proof.propose(p["claim"]) for p in proposals]
    strict, initial, requests = {}, [], []
    for p, packet in zip(proposals, packets):
        if packet["kind"] == "open":
            initial.append("open")
        else:
            requests.append((p["claim"], packet))
            status, _ = d2proof.submission(p["claim"], packet)
            initial.append(status)
            if status == "proved" and p["op"] == "lt":
                strict[d2journal.encode(p["claim"])] = p["seq"]
    derivations = {}
    arms = []
    for method in METHODS:
        rows = []
        for p, packet, status in zip(proposals, packets, initial):
            i = p["seq"]
            row = _row(i, status, packet.get("word"))
            if method != "direct" and status == "open" and p["op"] == "le":
                law = p["claim"]["law"]
                key = d2journal.encode({"law": dict(law, body=["lt", *law["body"][1:]])})
                source = strict.get(key)
                if source is not None and (source < i or method == "revisit"):
                    row.update(source=source, closed=max(i, source))
                    derivations[i] = source
            rows.append(row)
        arms.append(_arm(method, rows))
    expected = dict(format=FORMAT, plan_id=d2journal.digest(plan),
                    claims=list(map(compact, proposals)), arms=arms)
    if d2journal.encode(report) != d2journal.encode(expected):
        raise ValueError("proof-memory report disagrees with direct attempts or dependencies")
    checked_count = 0
    if replay:
        checked_count = replay_direct(requests)
        for i, source in derivations.items():
            claim, _ = d2compose.weaken(packets[source-1])
            if d2journal.encode(claim) != d2journal.encode(proposals[i-1]["claim"]):
                raise ValueError("Lean replay derived the wrong target")
            checked_count += 1
    return dict(mode="Lean" if replay else "integrity", replayed=checked_count,
                plan_id=expected["plan_id"], proofs={a["method"]: len(a["summary"]["proved"])
                                                      for a in arms})
