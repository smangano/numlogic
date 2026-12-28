"""Audit saved M15 outputs without running search.

Optional --events reads the raw local proposal tapes, verifying their hashes.
The compact committed records suffice for the mathematical replay.
"""
import argparse
import collections
import gzip
import hashlib
import json
from pathlib import Path
import statistics
import re

import m15
from oel.m15program import potential, Plan
from oel.m15trial import Trial
from oel.m15proof import EDGES, KEYS, accepts, kernel, project


# Only read data. No deserialization of arbitrary executable terms.
METRIC = re.compile(rb"\('(first|count|last|runs)', (True|False)\), '(flat|all)', [0-3], \d+, \('")
OUTCOME = re.compile(rb"\), ([0-6]), '([^']+)', ")


def frequencies(path, run):
    labels = collections.Counter()
    score = collections.Counter()
    totals = collections.Counter()
    sha = hashlib.sha256()
    with gzip.open(path, "rb") as f:
        for line in f:
            sha.update(line)
            m = METRIC.search(line)
            level, status = OUTCOME.search(line).groups()
            label = ".".join(x.decode() for x in m.groups())
            labels[label] += 1
            if level in (b"5", b"6"):
                score[label] += 1
            totals[status.decode()] += 1
    if sha.hexdigest() != run["trace"] or totals != run["counts"]:
        raise ValueError(f"altered proposal tape {path}")
    return {"method":run["method"], "seed":run["seed"], "trace":run["trace"],
            "proposals":labels, "priced_proposals":score}


def reproduce(r):
    """Replay the final *resolved* program in isolation, without a search."""
    cert = r["certificate"]
    plan = Plan(*(tuple(x) if isinstance(x, list) else x for x in cert["plan"]))
    trial = Trial(r["method"], r["seed"])
    if plan.reader[0] == "use":
        trial.prefix(tuple(cert["reader"]))
    trial.at = r["attempts"]
    trial.attempt(plan)
    if json.loads(json.dumps(trial.evidence)) != cert:
        raise ValueError("the saved procedure did not reproduce its proof")


def prefix_prices(edges):
    """Least prices on a closed deterministic graph, independent of relaxation.

    A feasible price dominates every prefix gain. With no positive cycle
    the maximum occurs by the first repeated vertex, including length 0.
    """
    succ = {u: (v, d) for u, v, d in edges}
    if len(succ) != len(edges) or any(v not in succ for v, _ in succ.values()):
        raise ValueError("expected exactly one successor per vertex")
    least = {}
    for u in succ:
        seen = set()
        v, gain, peak = u, 0, 0
        while v not in seen:
            seen.add(v)
            v, delta = succ[v]
            gain += delta
            peak = max(peak, gain)
        least[u] = peak
    if any(least[u] < least[v] + d for u, v, d in edges):
        raise ValueError("positive cycle")
    return least


def check_minimum(runs):
    """Post-trial check with private transitions. Never called by the search."""
    least = prefix_prices(EDGES)
    table = [least.get(k, 0) for k in KEYS]
    if not accepts(table) or potential(EDGES) != least:
        raise ValueError("minimum disagrees with price relaxation")
    kernel(table)
    wins = [r["certificate"]["prices"] for r in runs if r["success"]]
    matches = sum(all(p == least[k] for k, p in zip(KEYS, prices) if k in least)
                  for prices in wins)
    print("Least prices on applicable rows:", len(least), "maximum", max(table),
          "positive", sum(x > 0 for x in table), "matches", matches, "of", len(wins))


def feature_counts(data, histograms):
    """Pair the saved histograms to the runs without pooling the masked reruns."""
    def key(r):
        return r["method"], r["seed"], r["trace"]

    indexed = {key(h): h for h in histograms}
    if len(indexed) != len(histograms):
        raise ValueError("duplicate histogram")
    stats = {}
    for group in ("runs", "audits"):
        for r in data[group]:
            h = indexed.pop(key(r), None)
            if h is None or sum(h["proposals"].values()) != r["attempts"] or (
                    sum(h["priced_proposals"].values()) !=
                    r["counts"].get("price", 0) + r["counts"].get("closed", 0)):
                raise ValueError("missing or mismatched histogram")
            totals = stats.setdefault((group, r["method"]), collections.Counter())
            totals.update(attempts=r["attempts"], cpu=r["cpu"],
                          feature=h["proposals"].get("first.True.flat", 0),
                          priced=sum(h["priced_proposals"].values()),
                          priced_feature=h["priced_proposals"].get("first.True.flat", 0))
    if indexed:
        raise ValueError("unmatched histogram")
    return stats


def audit(data, events=None, out=None, programs=False, saved=None):
    m15.validate(data, replay=True)
    check_minimum(data["runs"])
    for method in m15.METHODS:
        subset = [r for r in data["runs"] if r["method"] == method]
        print(method, "proofs", sum(r["success"] for r in subset),
              "worker CPU", round(sum(r["cpu"] for r in subset), 3),
              "median", round(statistics.median(r["cpu"] for r in subset), 3),
              "attempts", sum(r["attempts"] for r in subset),
              "tables", sum(r["tables"] for r in subset))
    full, active = set(), set()
    histograms = []
    for r in data["runs"] + data["audits"]:
        cert = r["certificate"]
        if cert:
            if programs:
                reproduce(r)
            edges = [(tuple(x), tuple(y), d) for x, y, d in cert["edges"]]
            price = potential(edges)
            if price is None or project(price, cert["period"]) != cert["prices"]:
                raise ValueError("price synthesis disagrees with saved sample graph")
            full.add(tuple(cert["prices"]))
            active.add(tuple(v for (_, i, h, _), v in zip(KEYS, cert["prices"])
                             if (i+h) % 2))
        if events:
            key = "delete" if r["mask"] else "main"
            path = events / f"{key}-{r['method']}-{r['seed']}.gz"
            histograms.append(frequencies(path, r))
    if saved and saved.exists():
        stored = json.loads(saved.read_text())
        if events and histograms != stored:
            raise ValueError("event histograms disagree with saved counts")
        histograms = stored
    if histograms:
        for key, h in feature_counts(data, histograms).items():
            n = h["attempts"]
            print(*key, "first.True.flat", h["feature"], "of", n,
                  f"({h['feature']/n:.2%})" if n else "(no proposals)",
                  "priced", h["priced_feature"], "of", h["priced"],
                  "proposals/CPU second", round(n/h["cpu"], 1))
    if events and out:
        m15.dump(out, histograms)
    print("Distinct tables, raw and on parity-compatible rows:", len(full), len(active))
    print("Price histogram on each active table:", [sorted(collections.Counter(x).items())
                                                    for x in sorted(active)])
    if events:
        print("All event counts and digests match.")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--report", type=Path, default=m15.DEFAULT)
    p.add_argument("--events", type=Path)
    p.add_argument("--histograms", type=Path)
    p.add_argument("--programs", action="store_true", help="rerun only the final resolved proposals")
    args = p.parse_args()
    audit(json.loads(args.report.read_text()), args.events, args.histograms, args.programs,
          args.report.with_name('histograms.json'))
