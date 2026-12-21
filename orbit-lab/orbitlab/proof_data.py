"""M10 population, observation grants and evidence checks. No proof generation."""

from collections import defaultdict
from hashlib import sha256
from math import isfinite
from time import process_time

from . import scan

CONTROLS = {2574: "C", 2457: "P", 1710: "P"}
RETIRED = set(CONTROLS) | {
    17169, 321, 25902, 28350, 315, 1494, 9450, 10134, 13814, 13815, 13820, 14031,
    14247, 14252, 17262, 23649, 40338, 40374, 40554,
}
METHODS = ("C", "P")
VIEWS = ("G", "B", "O", "GB", "GO", "BO", "GBO")


def _tick_keys(codes):
    """Equal keys iff the retained bit streams agree on every finite input.

    Partition all states by their two outputs and continuation classes until
    stable. A first bit chooses a state and has its emission discarded.
    """
    edges = []
    for i, code in enumerate(codes):
        rows = scan.transitions(code)
        edges.extend((3*i + q, b, 3*i + r, d)
                     for (q, b), (r, d) in zip(rows[::2], rows[1::2]))
    colors = [0] * len(edges)
    while True:
        palette = {}
        new = [palette.setdefault((b, colors[q], d, colors[r]), len(palette))
               for q, b, r, d in edges]
        if new == colors:
            break
        colors = new
    return [(colors[q], colors[r]) for q, _, r, _ in edges[::3]]


def population():
    """Join same-rule families and identical ticks, then retire or split whole groups."""
    codes = sorted(scan.canonical_codes())
    if len(set(codes)) != 4176 or len(codes) != 4176 or not RETIRED.issubset(codes):
        raise ValueError("unexpected three-state census")
    families = {code: scan.family(code) for code in codes}
    parent = {key: key for key in families.values()}

    def root(k):
        while k != parent[k]:
            parent[k] = parent[parent[k]]
            k = parent[k]
        return k

    first = {}
    for code, tick in zip(codes, _tick_keys(codes)):
        a = root(families[code])
        b = root(first.setdefault(tick, a))
        parent[max(a, b)] = min(a, b)

    groups = defaultdict(list)
    for code in codes:
        groups[root(families[code])].append(code)
    retired = {root(families[c]) for c in RETIRED}
    keys = sorted(groups.keys() - retired,
                  key=lambda k: sha256(f"M10-v1/{groups[k][0]}".encode()).digest())
    reserved = set(keys[4::5])
    rows = []
    for code in codes:
        key = root(families[code])
        split = "retired" if key in retired else "evaluation" if key in reserved else "development"
        rows.append({"code": code, "family": key, "rule": families[code], "split": split})
    return rows


def observe(code):
    """Measure each grant separately. Only the resulting numbers reach learners."""
    signals, costs = {}, {}
    for view in ("G", "B", "O", "R", "K", "D"):
        start = process_time()
        if view == "K":
            data = scan.count_features(code)
        elif view == "D":
            zero = scan.transitions(code)[::2]
            data = {"two_ones": int(any(b and zero[q][1] for q, b in zero))}
        else:
            data = scan.features(code, view)
        costs[view] = process_time() - start
        if not data or not all(isfinite(v) for v in data.values()):
            raise ValueError(f"invalid {view} features for scanner {code}")
        signals[view] = data
    return {"signals": signals, "costs": costs}


def validate_labels(rows, budget):
    ids, splits = set(), {}
    for row in rows:
        if row["code"] in ids or splits.setdefault(row["family"], row["split"]) != row["split"]:
            raise ValueError("repeated scanner or family split across partitions")
        ids.add(row["code"])
        for method in METHODS:
            r = row.get(method, {})
            if r.get("status") not in ("checked", "exhausted", "timeout"):
                raise ValueError(f"missing or invalid {method} measurement for scanner {row['code']}")
            if not 0 <= r["seconds"] < float("inf"):
                raise ValueError("invalid proof cost")
            if r["status"] == "checked" and r["seconds"] > budget:
                raise ValueError("proof returned after deadline")


def overlap(rows):
    counts = dict.fromkeys(("C_only", "P_only", "both", "neither", "timeouts"), 0)
    groups = defaultdict(set)
    for row in rows:
        hits = [m for m in METHODS if row[m]["status"] == "checked"]
        key = "both" if len(hits) == 2 else hits[0] + "_only" if hits else "neither"
        counts[key] += 1
        counts["timeouts"] += sum(row[m]["status"] == "timeout" for m in METHODS)
        groups[key].add(row["family"])
    counts["families"] = {k: len(groups[k]) for k in ("C_only", "P_only", "both", "neither")}
    counts["union"] = len(rows) - counts["neither"]
    counts["gain_over_best_single"] = min(counts["C_only"], counts["P_only"]) / max(1, len(rows))
    return counts
