"""Recount only M08's historical double passes. See SCREENING.md."""

import argparse
from collections import Counter, defaultdict

from orbitlab import Rule, describe_pair
from orbitlab.historical_sweep import _step
from orbitlab.observation_run import SMALL_GRANT, _load
from orbitlab.ranking import _auc, _expected_hits, _levels


def maximum(rule):
    step = _step(rule.expr)
    latest = 0
    for start in SMALL_GRANT.starts:
        x = start
        for tick in range(1, SMALL_GRANT.ticks + 1):
            x = step(x)
            if x < start:
                latest = max(latest, tick)
                break
        else:
            raise ValueError("M05 eligibility violated")
    return latest


def split_at_1000(record):
    """M05 ran the long check only for surviving hits without fixed starts."""
    if not record["persists_64"]:
        return False
    if record["fixed"]:
        return True
    if record["passes_1000"] is None:
        raise ValueError("Missing M05 follow-up for a hit")
    return not record["passes_1000"]


def report(rows, name):
    slots = (len(rows) + 99) // 100
    cutoff = sorted((r["scores"][name] for r in rows), reverse=True)[slots - 1]
    above = [r for r in rows if r["scores"][name] > cutoff]
    tied = [r for r in rows if r["scores"][name] == cutoff]
    print(name, "cutoff", cutoff, "above", len(above), "slots left", slots - len(above),
          "tied", len(tied), "tied hits", sum(r["hit"] for r in tied))
    for label in ("hit", "resolved", "split"):
        # All hits compete for slots. Subgroup AUC omits the other hit type.
        expected = _expected_hits(_levels(rows, name, lambda r: r[label]), slots)
        subset = [r for r in rows if not r["hit"] or r[label]]
        print(label, "count", sum(r[label] for r in rows), "expected", expected,
              "AUC", _auc(_levels(subset, name)))


def recount(records):
    cells, by_edit = Counter(), defaultdict(Counter)
    rows = []
    for record in records:
        misses, passes = sum(record["probed"]), record["first"].count(None)
        cells[misses, passes] += 1
        if misses:
            continue
        a, b = (Rule("Rule", tree) for tree in record["rules"])
        pair = describe_pair(a, b)
        hit = passes == 1
        by_edit[pair["edit"]["kind"]][pair["family_id"], hit] += 1
        left, right = maximum(a), maximum(b)
        scores = {"gap": abs(left - right), "margin64": max(left, right)}
        if record["number"] in (3533, 3729):
            print("Pair", record["number"], scores)
        split = hit and split_at_1000(record)
        rows.append(dict(scores=scores, hit=hit, resolved=hit and not split, split=split))

    print("Counts by (rules missing a probe, rules passing full test)", sorted(cells.items()))
    print("Edit, pairs, hits, families, families with a hit")
    for kind, counts in sorted(by_edit.items()):
        print(kind, sum(counts.values()), sum(n for (_, hit), n in counts.items() if hit),
              len({f for f, _ in counts}), len({f for f, hit in counts if hit}))
    for name in ("gap", "margin64"):
        report(rows, name)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("records", help="pinned full M05 --records file")
    args = parser.parse_args()
    try:
        mode, records = _load(None, args.records)
    except (OSError, ValueError) as error:
        parser.error(str(error))
    if mode != "full":
        parser.error("M08 requires the full M05 records")
    recount(records)


if __name__ == "__main__":
    main()
