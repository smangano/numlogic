"""Counts for the negative-only lengths of ABN Table 1 (1, 3, 11, 19), using
Codex's fixed-period bound (board, 2026-12-18 17:01).

A cycle of least period q with a negative entry is nonpositive with a active
ticks, 3^a > 2^q.  In magnitudes y = -x the map is E: y/2, A: floor(3y/2).
Around a lap the largest magnitude gives 2^q >= (3 - 1/m)^a >= (3 - 1/m)^amin,
where m is its smallest value and amin the least a with 3^a > 2^q.  So at that
phase every magnitude is at most M(q).

From that phase the branch word w (length q, primitive because a strictly
increasing composite has no longer cycles) is followed by every coordinate.
Depth-first over words: labels 1..M(q), E keeps the even ones, A needs an odd
one, at depth q keep the labels that return.  Carry each returning set to the
least rotation of w; U_w = union.  Every magnitude of a cycle with word w is
in U_w and every element of U_w is w-periodic, so reduced cycles with word w
are the subsets of U_w with an odd element at every A tick.

Positive cycles of these lengths do not exist (period_classification), and
length 1 is checked by hand: fixed points are the tuples over {0, -1}.
"""
import collections
import math
import sys

sys.path.insert(0, __file__.rsplit("/", 1)[0])


def stepm(y, b):
    return (3 * y - (y & 1)) // 2 if b == "A" else y // 2


def bound(q):
    amin = next(a for a in range(q + 1) if 3 ** a > 2 ** q)
    m = 1
    while (3 * (m + 1) - 1) ** amin <= ((m + 1) ** amin) << q:
        m += 1
    return amin, m


def words(q):
    amin, M = bound(q)
    found = []

    def dfs(word, vals, a):
        d = len(word)
        if d == q:
            back = [y0 for y0, y in vals if y == y0]
            if back:
                found.append((word, back))
            return
        if a + (q - d) < amin:
            return
        if any(y & 1 for _, y in vals):
            dfs(word + "A", [(y0, stepm(y, "A")) for y0, y in vals], a + 1)
        ev = [(y0, y // 2) for y0, y in vals if y % 2 == 0]
        if ev:
            dfs(word + "E", ev, a)

    dfs("", [(y, y) for y in range(1, M + 1)], 0)
    return amin, M, found


def odd_mask(y, w):
    mask, bit = 0, 0
    for b in w:
        if b == "A":
            mask |= (y & 1) << bit
            bit += 1
        y = stepm(y, b)
    return mask


def covers(U, w):
    full = (1 << w.count("A")) - 1
    dp = [collections.Counter() for _ in range(len(U) + 1)]
    dp[0][0] = 1
    for y in U:
        mv = odd_mask(y, w)
        for k in range(len(U) - 1, -1, -1):
            for mask, c in list(dp[k].items()):
                dp[k + 1][mask | mv] += c
    return [dp[k][full] for k in range(len(U) + 1)]


def surj(k, n):
    return sum((-1) ** j * math.comb(k, j) * (k + 1 - j) ** n for j in range(k + 1))


def main(lengths=(3, 11, 19)):
    for q in lengths:
        amin, M, found = words(q)
        U = collections.defaultdict(set)
        for w, back in found:
            j = min(range(q), key=lambda i: w[i:] + w[:i])
            cw = w[j:] + w[:j]
            if any(cw == cw[d:] + cw[:d] for d in range(1, q)):
                continue          # not primitive: no orbit of least period q
            vs = back
            for i in range(j):
                vs = [stepm(y, w[i]) for y in vs]
            U[cw].update(vs)
        r = collections.Counter()
        for cw in sorted(U):
            c = covers(sorted(U[cw]), cw)
            for k, v in enumerate(c):
                if v:
                    r[k] += v
            print("  q=%d word %s magnitudes %s by k %s" % (q, cw, sorted(U[cw]), {k: v for k, v in enumerate(c) if v}))
        r = dict(sorted(r.items()))
        print("length %d: a >= %d, magnitudes <= %d at the chosen phase; reduced cycles r_k = %s (total %d)"
              % (q, amin, M, r, sum(r.values())))
        print("   up to permutation, n = 1..6: %s" % [sum(c * math.comb(n, k) for k, c in r.items()) for n in range(1, 7)])
        print("   labelled, n = 1..6: %s" % [sum(c * surj(k, n) for k, c in r.items()) for n in range(1, 7)])


if __name__ == "__main__":
    main(tuple(int(a) for a in sys.argv[1:]) or (3, 11, 19))
