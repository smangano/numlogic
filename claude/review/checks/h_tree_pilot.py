"""Pilot of Codex's H-pruned word tree for a 24/65 cycle of the tuple map in
any dimension (board, 2026-12-18 15:11 UTC; notes/lattice-coordinate-covers.md).

For an odd maximum m <= 1191, start with every label 1..m at its own value.
Branch on the next tick:
  A  allowed if some surviving label is odd (that odd set is recorded as a
     witness set); every value x -> (3x + (x mod 2)) / 2; then require
     x_t^41 2^(41 t) >= m^41 2^(65 a_t) for the value x_t of label m.
  E  allowed if label m is even; odd labels are deleted, the rest halve; every
     recorded witness set must still meet the survivors.  E leaves H unchanged.
Stop a branch when the survivors' tuple equals their tuple at an earlier time;
then the segment between is a full period of every surviving subset, and its
all-even fraction is compared with 24/65.

Usage: h_tree_pilot.py LO HI CAP BUDGET_SECONDS   (full run: 1 1191 20000000 3000)
       h_tree_pilot.py --validate

Reports, for each m in the range given, whether the tree was exhausted within
the node cap, its size and depth, and any segment with fraction 24/65.
Imports nothing from the repository.
"""
import math
import sys
import time
from fractions import Fraction

P, N = 65, 41
TARGET = Fraction(P - N, P)


def h_ok(m, x, t, a):
    d = N * (math.log2(x) - math.log2(m)) - (P * a - N * t)
    if d > 1e-7:
        return True
    if d < -1e-7:
        return False
    e = P * a - N * t
    return (x ** N << max(-e, 0)) >= (m ** N << max(e, 0))


def explore(m, cap):
    labels0 = tuple(range(1, m + 1))
    # node: (labels, values, wits, t, a, hist, word)
    # hist: dict value_of_m -> list of (t, dict label->value)
    stack = [(labels0, labels0, (), 0, 0, {m: [(0, dict(zip(labels0, labels0)))]}, "")]
    nodes = maxdepth = repeats = 0
    hits = []
    while stack:
        labels, vals, wits, t, a, hist, word = stack.pop()
        nodes += 1
        if nodes > cap:
            return False, nodes, maxdepth, repeats, hits
        maxdepth = max(maxdepth, t)
        xm = vals[-1]
        children = []
        # A
        odd = frozenset(l for l, v in zip(labels, vals) if v & 1)
        if odd:
            nv = tuple((3 * v + (v & 1)) // 2 for v in vals)
            if h_ok(m, nv[-1], t + 1, a + 1):
                children.append((labels, nv, wits + (odd,), t + 1, a + 1, "A"))
        # E
        if xm % 2 == 0:
            keep = [(l, v // 2) for l, v in zip(labels, vals) if v % 2 == 0]
            kl = tuple(l for l, _ in keep)
            ks = set(kl)
            if all(w & ks for w in wits):
                children.append((kl, tuple(v for _, v in keep), wits, t + 1, a, "E"))
        for cl, cv, cw, ct, ca, b in children:
            cur = dict(zip(cl, cv))
            rep = None
            for (s, old) in hist.get(cv[-1], ()):
                if all(old[l] == cur[l] for l in cl):
                    rep = s
                    break
            w2 = word + b
            if rep is not None:
                repeats += 1
                seg = w2[rep:]
                frac = Fraction(seg.count("E"), len(seg))
                if frac == TARGET:
                    hits.append((m, rep, len(seg), cl[:10]))
                continue
            h2 = dict(hist)
            h2[cv[-1]] = hist.get(cv[-1], []) + [(ct, cur)]
            stack.append((cl, cv, cw, ct, ca, h2, w2))
    return True, nodes, maxdepth, repeats, hits


def set_ratio(p, n):
    global P, N, TARGET
    P, N, TARGET = p, n, Fraction(p - n, p)


def max_m():
    x = 1
    while (3 * (x + 2) + 1) ** N >= (1 << P) * (x + 2) ** N:
        x += 2
    return x


def validate(cap=3000000):
    """At the fraction of a known cycle the tree must report that cycle."""
    for p, n in ((5, 3), (8, 5), (46, 29)):
        set_ratio(p, n)
        found, capped = [], 0
        for m in range(1, max_m() + 1, 2):
            ok, nodes, depth, reps, hits = explore(m, cap)
            capped += not ok
            found += hits
        print("validation at all-even fraction %s: maxima up to %d, capped %d, cycles reported at that fraction: %d, e.g. %s"
              % (TARGET, max_m(), capped, len(found), found[:3]))
    set_ratio(65, 41)


def main(lo=1, hi=1191, cap=200000, budget=240):
    start = time.time()
    done = []
    for m in range(lo, hi + 1, 2):
        ok, nodes, depth, reps, hits = explore(m, cap)
        done.append((m, ok, nodes, depth, reps))
        if hits:
            print("HIT", hits)
        if not ok:
            print("m=%d: node cap %d reached (depth %d)" % (m, cap, depth))
        if time.time() - start > budget:
            break
    fin = [d for d in done if d[1]]
    print("exhausted %d of %d maxima tried (m = %d..%d); largest tree %s; deepest %s"
          % (len(fin), len(done), lo, done[-1][0],
             max(fin, key=lambda d: d[2])[:3] if fin else None,
             max(fin, key=lambda d: d[3])[::3] if fin else None))


if __name__ == "__main__":
    if "--validate" in sys.argv:
        validate()
    else:
        args = [int(a) for a in sys.argv[1:]]
        main(*args)
