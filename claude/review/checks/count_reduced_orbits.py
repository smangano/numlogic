"""Count nonnegative cycles of the shared-branch map C_n by length, in every
dimension n (ABN Open Problem 2, for the lengths 2, 5, 8, 46).

Why this is complete (board, 2026-12-18 16:44):
  * every nonzero cycle with all-even fraction >= 24/65 is nonnegative and,
    from a minimum of H = x^41 2^(41t-65a), follows an unpruned path of the
    24/65 tree to a repeat leaf; every leaf closes on a primitive word of
    length 2, 5, 8 or 46, and these lengths have fraction >= 24/65;
  * conversely any nonnegative cycle of length 2, 5, 8 or 46 has fraction
    > 1 - 1/log2 3 with denominator <= 46 < 149, hence >= 24/65.
At a leaf the surviving values V repeat under the segment word w.  Rotate w
to its least rotation and carry V along.  U_w = union of all such V.  Every
value of a cycle with word w lies in U_w (it is a subset of some leaf's rows),
and every value of U_w is w-periodic, so the reduced cycles with word w
(distinct positive values, zeros and repeats deleted) are exactly the subsets
of U_w that contain an odd value at every A tick.  Each has least period |w|.

Up to permutation of coordinates, a reduced cycle with k values gives C(n, k)
cycles in Z^n (multiplicities >= 1 plus zero padding).  Without permutations
it gives sum_j (-1)^j C(k, j) (k + 1 - j)^n.  The zero tuple is separate.
"""
import collections
import math
import sys
import time

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from h_tree_pilot import h_ok   # noqa: E402


def step(v, b):
    return (3 * v + (v & 1)) // 2 if b == "A" else v // 2


def leaves(m, out):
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
                out.append((w2[rep:], tuple(cv)))
                continue
            h2 = dict(hist)
            h2[cv[-1]] = hist.get(cv[-1], []) + [(ct, cur)]
            stack.append((cl, cv, cw, ct, ca, h2, w2))


def canonical(word, values):
    q = len(word)
    j = min(range(q), key=lambda i: word[i:] + word[:i])
    vs = list(values)
    for i in range(j):
        vs = [step(v, word[i]) for v in vs]
    return word[j:] + word[:j], vs


def periodic(v, w):
    x = v
    for b in w:
        if b == "E" and x & 1:
            return False
        x = step(x, b)
    return x == v


def odd_mask(v, w):
    mask, bit, x = 0, 0, v
    for b in w:
        if b == "A":
            mask |= (x & 1) << bit
            bit += 1
        x = step(x, b)
    return mask


def count_covers(U, w):
    """dp[k][mask]: number of k-subsets of U whose odd sets union to mask."""
    a = w.count("A")
    full = (1 << a) - 1
    dp = [collections.Counter() for _ in range(len(U) + 1)]
    dp[0][0] = 1
    for v in U:
        mv = odd_mask(v, w)
        for k in range(len(U) - 1, -1, -1):
            for mask, c in list(dp[k].items()):
                dp[k + 1][mask | mv] += c
    return [dp[k][full] for k in range(len(U) + 1)]


def main():
    t0 = time.time()
    out = []
    for m in range(1, 1192, 2):
        leaves(m, out)
    U = collections.defaultdict(set)
    for w, vals in out:
        cw, vs = canonical(w, vals)
        U[cw].update(vs)
    print("leaves %d, distinct cyclic words %d  (%.0f s)" % (len(out), len(U), time.time() - t0))
    bylen = collections.defaultdict(lambda: collections.Counter())
    for w in sorted(U, key=lambda w: (len(w), w)):
        vals = sorted(U[w])
        assert all(periodic(v, w) for v in vals), w
        r = count_covers(vals, w)
        for k, c in enumerate(r):
            if c:
                bylen[len(w)][k] += c
        print("word %-46s |U| = %2d  values %s  reduced cycles by k: %s"
              % (w, len(vals), vals, {k: c for k, c in enumerate(r) if c}))
    print()
    for q in sorted(bylen):
        r = dict(sorted(bylen[q].items()))
        print("length %2d: reduced cycles r_k = %s, total %d" % (q, r, sum(r.values())))
        perm = [sum(c * math.comb(n, k) for k, c in r.items()) for n in range(1, 9)]
        lab = [sum(c * sum((-1) ** j * math.comb(k, j) * (k + 1 - j) ** n for j in range(k + 1))
                   for k, c in r.items()) for n in range(1, 9)]
        print("   up to permutation, n = 1..8: %s" % perm)
        print("   labelled (Z^n as is), n = 1..8: %s" % lab)


if __name__ == "__main__":
    main()
