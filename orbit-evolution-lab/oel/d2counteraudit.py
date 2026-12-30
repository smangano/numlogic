"""Audit the counterexample experiment without trusting statuses, links or claims."""

from itertools import islice, product

from . import d2counterexamples as experiment
from . import d2journal, d2lean, d2proof


def _shortest():
    # Same order as the producer. Every possible pool member is in this set.
    for n in range(7):
        yield from product((False, True), repeat=n)


def analyze(report):
    """Paired contrasts, computed only after all arms finish. No verifier credit."""
    arms = {arm["method"]: arm["rows"] for arm in report["arms"]}
    hits = {k: {r["seq"] for r in rows if r["status"] == "screened"}
            for k, rows in arms.items()}
    proposals = report["claims"]
    words, both_changed, by_source = {}, [], []
    shortest_hits = set()
    shortest_tests = 0
    for p, row in zip(proposals, arms["shared"]):
        # The control can use the current size, never the contents, of memory.
        candidates = ((w, None) for w in islice(_shortest(), len(words)))
        tests, hit = experiment.screen(p, candidates)
        shortest_tests += tests
        if hit is not None:
            shortest_hits.add(p["seq"])
        if row["status"] == "refuted":
            words.setdefault(tuple(row["word"]), row["seq"])
            by_source.append(dict(seq=row["seq"], word=row["word"], screens=[]))
        elif row["source"] is not None:
            source = proposals[row["source"]-1]
            if p["left"] != source["left"] and p["right"] != source["right"]:
                both_changed.append(row["seq"])
            owner = next(entry for entry in by_source if entry["seq"] == row["source"])
            owner["screens"].append(row["seq"])
    hits["shortest"] = shortest_hits
    contrasts = {}
    for key in ("same", "fixed", "shortest"):
        contrasts[key] = dict(shared_only=sorted(hits["shared"] - hits[key]),
                              control_only=sorted(hits[key] - hits["shared"]),
                              both=sorted(hits[key] & hits["shared"]))
    return dict(both_changed=both_changed, by_source=by_source, contrasts=contrasts,
                shortest_tests=shortest_tests, shortest_hits=sorted(shortest_hits))


def _structural(claim, packet):
    # This determines expected bookkeeping only. It grants no theorem.
    return d2proof.submission(claim, packet)[0]


def _replay(report):
    # Certify the eager claims AND the actual words cited by filters. A screen
    # can have a different witness from the one the producer found on its own.
    requests = {}
    for arm in report["arms"]:
        for p, row in zip(report["claims"], arm["rows"]):
            if row["status"] == "open":
                continue
            claim = p["claim"]
            if row["word"] is not None:
                packet = dict(format=d2proof.FORMAT, claim=claim, kind="word", word=row["word"])
                expected = "refuted"
            else:
                packet = d2proof.propose(claim)
                expected = "proved"
            requests[d2journal.digest(packet)] = (claim, packet, expected)
    jobs = list(requests.values())
    for pos in range(0, len(jobs), 16):
        batch = jobs[pos:pos+16]
        _, results = d2lean.replay([(c, p) for c, p, _ in batch])
        if results != [s for _, _, s in batch]:
            raise ValueError("Lean replay disagrees with the experiment")
    return len(jobs)


def verify(plan, report, *, replay=False):
    """Regenerate all deterministic fields. Times can only be checked for consistency."""
    expected = experiment._execute(plan, _structural)
    if (type(report) is not dict or type(report.get("arms")) is not list
            or len(report["arms"]) != len(expected["arms"])):
        raise ValueError("invalid counterexample report")
    for saved, generated in zip(report["arms"], expected["arms"]):
        if (type(saved) is not dict or type(saved.get("rows")) is not list
                or len(saved["rows"]) != len(generated["rows"])):
            raise ValueError("invalid proposal ledger")
        for row, fresh in zip(saved["rows"], generated["rows"]):
            if type(row) is not dict:
                raise ValueError("invalid proposal record")
            lean, elapsed = row.get("lean_us"), row.get("elapsed_us")
            if (type(lean) is not int or type(elapsed) is not int or not 0 <= lean <= elapsed
                    or (lean > 0) != (fresh["status"] in ("proved", "refuted"))):
                raise ValueError("inconsistent checker time")
            fresh.update(lean_us=lean, elapsed_us=elapsed)
        generated["summary"] = experiment.summarize(generated["rows"], expected["claims"])
    expected["analysis"] = analyze(expected)
    if d2journal.encode(report) != d2journal.encode(expected):
        raise ValueError("counterexample report differs from the reconstructed experiment")
    checked = _replay(expected) if replay else 0
    return dict(plan_id=expected["plan_id"], proposals=len(expected["claims"]),
                methods=len(expected["arms"]), replayed=checked,
                mode="Lean" if replay else "integrity")
