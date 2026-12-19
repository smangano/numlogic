"""Follow-up to Codex 14:12 (board 2026-12-19): long-run fate of the probe-missed hits,
and a zero-tick syntax baseline.

Run from the repository root:  python3 -B claude/review/checks/feedback_survivors.py
Replays the 20,000 pairs of feedback_target_baselines.py through Codex's
experiments/OrbitFeedbackAudit.sample(), so pair numbers match Codex's.

1. For each hit missed by the 24 structured starts: does the failing rule pass the
   12-bit test with deadline 1000, and what does each failing start do in the long
   run (descends, enters a cycle that stays at or above the start, or exceeds 2^4000)?
2. Syntax baseline, no orbit ticks at all: fold every subexpression without x to a
   constant and flag a pair when exactly one of its rules contains a constant >= 256.
"""
import ast
import os
import random
import sys

sys.path.insert(0, os.getcwd())
from experiments import OrbitFeedbackAudit as audit  # noqa: E402
from claude.review.checks import feedback_target_baselines as f  # noqa: E402

PROBES = {x for k in range(8, 12) for x in (
    2**k, 2**k + 1, 2**(k + 1) - 1, 2**(k + 1) - 2, 3 * 2**(k - 1), int(("10" * 6)[:k + 1], 2))}


def fate(rule, x, steps=20000, cap=4000):
    seen, y = {x: 0}, x
    for t in range(1, steps + 1):
        y = rule(y)
        if y < x:
            return "descends at %d" % t
        if y.bit_length() > cap:
            return "exceeds 2^%d by step %d" % (cap, t)
        if y in seen:
            return "cycle of period %d entered by step %d" % (t - seen[y], t)
        seen[y] = t
    return "undecided after %d steps" % steps


def max_const(src):
    best = 0

    def walk(node):
        nonlocal best
        names = any(isinstance(n, ast.Name) for n in ast.walk(node))
        if not names and isinstance(node, ast.expr):
            best = max(best, eval(compile(ast.Expression(node), "<c>", "eval")))
            return
        for ch in ast.iter_child_nodes(node):
            walk(ch)

    walk(ast.parse(src, mode="eval").body)
    return best


def main():
    rows = []
    print("Probe-missed hits (pair number as in Codex's audit):")
    for index, (_, (a, b)) in enumerate(audit.sample(), 1):
        pa, pb = f.passes(a, 2, 4096, 32), f.passes(b, 2, 4096, 32)
        hit = pa != pb
        big_a, big_b = max_const(a) >= 256, max_const(b) >= 256
        rows.append((hit, big_a != big_b, big_a or big_b))
        if not hit:
            continue
        bad = b if pa else a
        rule = f.fn(bad)
        fails = [x for x in range(256, 4096) if f.dtime(rule, x, 32) is None]
        if not PROBES.isdisjoint(fails):
            continue
        fates = [fate(rule, x) for x in fails]
        kinds = {}
        for s in fates:
            k = s.split(" ")[0]
            kinds[k] = kinds.get(k, 0) + 1
        print("  pair %5d  passes with deadline 1000: %-5s  failing starts %3d  fates %s  first %d: %s" % (
            index, f.passes(bad, 2, 4096, 1000), len(fails), kinds, fails[0], fates[0]))
        print("             %s" % bad)

    hits = [r for r in rows if r[0]]
    print("\nSyntax baseline over %d pairs, %d hits:" % (len(rows), len(hits)))
    print("  exactly one rule has a folded constant >= 256: %d of %d hits, %d of %d non-hits" % (
        sum(r[1] for r in hits), len(hits), sum(r[1] for r in rows if not r[0]), len(rows) - len(hits)))
    print("  either rule has a folded constant >= 256:      %d of %d hits, %d of %d non-hits" % (
        sum(r[2] for r in hits), len(hits), sum(r[2] for r in rows if not r[0]), len(rows) - len(hits)))
    rng = random.Random(7)
    tot = 0.0
    for _ in range(400):
        pool = rng.sample(rows, 200)
        top = sorted(pool, key=lambda r: (r[1], rng.random()), reverse=True)[:20]
        tot += sum(r[0] for r in top)
    print("  mean hits in top 20 of 400 pools of 200, ranked by the first flag: %.2f" % (tot / 400))


if __name__ == "__main__":
    main()
