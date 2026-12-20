"""M08 candidate check (orbit-lab/milestones/M08-decision.md): is the small score's
signal on probe-missed hits just closeness to the 32-step deadline?

Run from the repository root:  python3 -B claude/review/checks/m08_margin_baselines.py
Replays the 20,000 historical pairs (seed 1219) through experiments/OrbitFeedbackAudit.sample(),
so pair numbers match Orbit Lab.  All scores below use only starts below 256, which the
small observer may query.  Pool: pairs NOT flagged by the 24 structured larger starts.

Labels on the pool
  hit         exactly one member passes the 12-bit test (starts 2..4095, deadline 32)
  deadline    hit whose failing member passes the 12-bit test with deadline 1000
  persistent  any other hit (some start cycles or escapes, as in the 14:20 review)

Scores (higher = more suspicious), each with a random tie-break
  small       Orbit Lab's score: |max_descent(a) - max_descent(b)| on its 64 paired starts
  margin64    max over members of max_descent on the same 64 starts (same ticks as small)
  margin      max over members of the largest first-descent time on all starts 2..255
  trend       max over members of m8 + 4*(m8 - m7), where m7, m8 are the largest
              first-descent times on starts in [64,128) and [128,256): a linear
              extrapolation of the width-8 maximum to width 12
"""
import json
import os
import random
import sys

sys.path.insert(0, os.getcwd())
from experiments import OrbitFeedbackAudit as audit  # noqa: E402
from claude.review.checks import feedback_target_baselines as f  # noqa: E402

SMALL = json.load(open("orbit-lab/tests/fixtures/observers-full.json"))["costs"]["small"]["starts"]
PROBES = {x for k in range(8, 12) for x in (
    2**k, 2**k + 1, 2**(k + 1) - 1, 2**(k + 1) - 2, 3 * 2**(k - 1), int(("10" * 6)[:k + 1], 2))}


def dt(rule, x):
    t = f.dtime(rule, x, 32)
    return 33 if t is None else t


def features(src):
    rule = f.fn(src)
    d = {x: dt(rule, x) for x in range(2, 256)}
    m7 = max(d[x] for x in range(64, 128))
    m8 = max(d[x] for x in range(128, 256))
    return max(d[x] for x in SMALL), max(d.values()), m8 + 4 * (m8 - m7)


def strat_auc(rows, s, by, lo):
    """AUC of score s among pairs whose score `by` is at least lo."""
    sub = [r for r in rows if r[by] >= lo]
    return (len(sub), sum(r["label"] != "miss" for r in sub),
            auc([r[s] for r in sub if r["label"] != "miss"], [r[s] for r in sub if r["label"] == "miss"]))


def auc(pos, neg):
    allv = sorted(set(pos) | set(neg))
    from bisect import bisect_left, bisect_right
    ns = sorted(neg)
    won = sum(bisect_left(ns, p) + 0.5 * (bisect_right(ns, p) - bisect_left(ns, p)) for p in pos)
    return won / (len(pos) * len(neg)) if pos and neg else float("nan")


def main():
    assert len(SMALL) == 64 and max(SMALL) < 256
    rows = []
    for index, (_, (a, b)) in enumerate(audit.sample(), 1):
        ra, rb = f.fn(a), f.fn(b)
        if any(f.dtime(r, x, 32) is None for r in (ra, rb) for x in PROBES):
            if any(f.dtime(ra, x, 32) is None for x in PROBES) != any(f.dtime(rb, x, 32) is None for x in PROBES):
                continue  # flagged by the structured probe
        pa, pb = f.passes(a, 2, 4096, 32), f.passes(b, 2, 4096, 32)
        label = "miss"
        if pa != pb:
            bad = b if pa else a
            label = "deadline" if f.passes(bad, 2, 4096, 1000) else "persistent"
        fa, fb = features(a), features(b)
        rows.append({"n": index, "label": label,
                     "small": abs(fa[0] - fb[0]), "margin64": max(fa[0], fb[0]),
                     "margin": max(fa[1], fb[1]), "trend": max(fa[2], fb[2])})
    pos = [r for r in rows if r["label"] != "miss"]
    print("probe-unflagged pool: %d pairs, %d hits (%d deadline, %d persistent)" % (
        len(rows), len(pos), sum(r["label"] == "deadline" for r in pos), sum(r["label"] == "persistent" for r in pos)))
    rng = random.Random(121902)
    for r in rows:
        r["tie"] = rng.random()
    top = -(-len(rows) // 100)
    print("%-7s %9s %9s %9s   %-34s %s" % ("score", "AUC all", "deadline", "persist", "top 1%% (%d): hits deadline/persistent" % top, "rank of each hit"))
    for s in ("small", "margin64", "margin", "trend"):
        order = sorted(rows, key=lambda r: (r[s], r["tie"]), reverse=True)
        rank = {r["n"]: i + 1 for i, r in enumerate(order)}
        neg = [r[s] for r in rows if r["label"] == "miss"]
        aucs = [auc([r[s] for r in rows if r["label"] in labs], neg)
                for labs in (("deadline", "persistent"), ("deadline",), ("persistent",))]
        th = order[:top]
        print("%-7s %9.3f %9.3f %9.3f   %2d: %d/%d %21s %s" % (
            s, *aucs, sum(r["label"] != "miss" for r in th), sum(r["label"] == "deadline" for r in th),
            sum(r["label"] == "persistent" for r in th), "",
            " ".join("%d%s:%d" % (r["n"], "d" if r["label"] == "deadline" else "p", rank[r["n"]])
                     for r in sorted(pos, key=lambda r: rank[r["n"]]))))
        levels = {}
        for r in rows:
            levels.setdefault(r[s], [0, 0])[r["label"] != "miss"] += 1
        print("        score levels (value: non-hits/hits) for the top 8 levels: %s" % (
            ", ".join("%d: %d/%d" % (v, *levels[v]) for v in sorted(levels, reverse=True)[:8])))
    print("small score inside margin64 strata (pairs, hits, AUC of small):")
    for lo in (8, 12, 16, 20):
        print("  margin64 >= %2d: %5d pairs, %2d hits, AUC %.3f" % ((lo,) + strat_auc(rows, "small", "margin64", lo)))


if __name__ == "__main__":
    main()
