"""Which cycle periods does the existing 24/65 sweep reach?  (Codex, board
2026-12-18 16:25, deductions A and B.)

Every nonzero nonnegative cycle whose all-even fraction is at least 24/65
has a phase (a minimum of H = x^41 2^(41t - 65a) over its first lap) from
which it follows an unpruned path of the 24/65 tree and ends at a repeat
leaf.  At a leaf closing the segment [s, t), any such cycle S inside the
surviving rows has least period p with q | p | (t - s), where q is the
primitive period of the segment's branch word.  So the leaves bound the
possible least periods.

Same tree as h_tree_pilot.explore (labels 1..m, A if some survivor odd with
the H test, E if label m even with witness coverage, stop at the first
repeat of the survivors' values), but every leaf is recorded.
Prints, over all odd m <= 1191, a table of (segment length, primitive word
period, all-even count) with the number of leaves of each kind.
"""
import collections
import sys
import time
from fractions import Fraction

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from h_tree_pilot import h_ok   # noqa: E402  (65/41 test, exact near equality)


def primitive(w):
    n = len(w)
    for q in range(1, n + 1):
        if n % q == 0 and w == w[:q] * (n // q):
            return q
    return n


def leaves(m, table):
    labels0 = tuple(range(1, m + 1))
    stack = [(labels0, labels0, (), 0, 0, {m: [(0, dict(zip(labels0, labels0)))]}, "")]
    while stack:
        labels, vals, wits, t, a, hist, word = stack.pop()
        children = []
        odd = frozenset(l for l, v in zip(labels, vals) if v & 1)
        if odd:
            nv = tuple((3 * v + (v & 1)) // 2 for v in vals)
            if h_ok(m, nv[-1], t + 1, a + 1):
                children.append((labels, nv, wits + (odd,), t + 1, a + 1, "A"))
        if vals[-1] % 2 == 0:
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
                key = (len(seg), primitive(seg), seg.count("E"))
                table[key][0] += 1
                if len(table[key][1]) < 2:
                    table[key][1].append((m, rep, tuple(cv)[:6]))
                continue
            h2 = dict(hist)
            h2[cv[-1]] = hist.get(cv[-1], []) + [(ct, cur)]
            stack.append((cl, cv, cw, ct, ca, h2, w2))


def main():
    t0 = time.time()
    table = collections.defaultdict(lambda: [0, []])
    for m in range(1, 1192, 2):
        leaves(m, table)
    print("repeat leaves: %d  (%.0f s)" % (sum(v[0] for v in table.values()), time.time() - t0))
    print("segment  primitive  all-even  fraction  >=24/65  leaves  examples (m, s, values)")
    for (L, q, e), (cnt, ex) in sorted(table.items()):
        f = Fraction(e, L)
        print("%7d %10d %9d  %-8s %7s %7d  %s" % (L, q, e, f, f >= Fraction(24, 65), cnt, ex))


if __name__ == "__main__":
    main()
