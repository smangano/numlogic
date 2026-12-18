"""Pilot for the nonpositive side (Codex, board 2026-12-18 16:25, last question).

Write y = -x >= 0.  On a nonpositive cycle the shared-branch map becomes
  E: y -> y/2 (all even),   A: y -> floor(3y/2) = (3y - (y mod 2))/2.
For all-even fraction <= 31/84 the height H' = y^53 2^(53t - 84a) does not
increase from lap to lap, so rotating to a maximum of H' over the first lap
gives H'_t <= H'_0 at every later tick.  Skipping E ticks, the first tick is A,
the maximum m is odd and (3m-1)^53 <= 2^84 m^53, i.e. m <= 8459 (the same
cutoff as Kucinski's search range -8461 < x < 0 in the plane).

Same label-set tree as the positive side, with the inequality reversed and the
repeat closure kept.  Records every closed segment (length, all-even count).
Usage: negative_pilot.py LO HI CAP
"""
import collections
import sys
import time
from fractions import Fraction


def ok(m, y, t, a):
    # y^53 2^(53t) <= m^53 2^(84a)
    e = 84 * a - 53 * t
    return (y ** 53 << max(-e, 0)) <= (m ** 53 << max(e, 0))


def explore(m, cap, table):
    labels0 = tuple(range(1, m + 1))
    stack = [(labels0, labels0, (), 0, 0, {m: [(0, dict(zip(labels0, labels0)))]}, "")]
    nodes = depth = 0
    while stack:
        labels, vals, wits, t, a, hist, word = stack.pop()
        nodes += 1
        if nodes > cap:
            return False, nodes, depth
        depth = max(depth, t)
        children = []
        odd = frozenset(l for l, v in zip(labels, vals) if v & 1)
        if odd:
            nv = tuple((3 * v - (v & 1)) // 2 for v in vals)
            if ok(m, nv[-1], t + 1, a + 1):
                children.append((labels, nv, wits + (odd,), t + 1, a + 1, "A"))
        if t > 0 and vals[-1] % 2 == 0:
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
                seg = w2[rep:]
                table[(len(seg), seg.count("E"))] += 1
                continue
            h2 = dict(hist)
            h2[cv[-1]] = hist.get(cv[-1], []) + [(ct, cur)]
            stack.append((cl, cv, cw, ct, ca, h2, w2))
    return True, nodes, depth


def main(lo, hi, cap):
    t0 = time.time()
    table = collections.Counter()
    sizes = []
    for m in range(lo, hi + 1, 2):
        done, nodes, depth = explore(m, cap, table)
        sizes.append((nodes, m, depth, done))
    fin = [s for s in sizes if s[3]]
    print("roots %d..%d: %d of %d exhausted (cap %d), %.0f s; largest %s; total nodes %d"
          % (lo, hi, len(fin), len(sizes), cap, time.time() - t0, max(sizes), sum(s[0] for s in sizes)))
    print("closed segments (length, all-even, fraction): count")
    for (L, e), c in sorted(table.items()):
        print("  %4d %4d  %-8s %d" % (L, e, Fraction(e, L), c))


if __name__ == "__main__":
    main(*[int(v) for v in sys.argv[1:4]])
