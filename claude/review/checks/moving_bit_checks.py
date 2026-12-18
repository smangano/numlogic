"""Checks for Codex's moving-bit criterion (notes/one-and-moving-bit.md,
board 2026-12-18 10:19 and 10:28 UTC).

Rules are generated directly in Codex's coordinates (A, Z), with q - 1 rows Z:
    A' = A_{i+h} AND L(x),      Z'_r = linear form of x  (r = 1 .. q-1),
where x is the radius-one neighbourhood (3q bits) and L, the Z forms and the
offset h are random.  Every such rule has one AND, fixes zero, and satisfies
Codex's hypothesis with l v = 1.  Up to a change of coordinates in each cell
these are all the rules in that branch.

For each rule and each ring width N this computes whether every start dies,
and if so the exact worst extinction time.  It then tests three statements.

  (1) Codex: dying at the single width 2q + 1 implies dying at every width.
  (2) Mine: dying at the odd widths 1, 3, 5 already implies dying at every
      width when q = 3 (the roots of unity of order 1, 3, 5 are 7 = 2q + 1
      distinct points).
  (3) Codex: the worst extinction time is at most q^2 + q - 1.

Part 4 estimates how often a random one-AND rule (q = 3, not built to
satisfy anything) admits Codex's hypothesis for some bit l and offset h.

Exhaustive over all 2^(qN) states with numpy.  Imports nothing from the
repository.
"""
import random
import numpy as np


def rot(x, k, N):
    """Row whose bit i is bit (i + k) mod N of x."""
    k %= N
    if k == 0:
        return x
    mask = (1 << N) - 1
    return ((x >> k) | (x << (N - k))) & mask


def lin(form, rows, N, q):
    """form: 3q-bit integer, bit (3r + (h+1)) selects row r at offset h."""
    acc = np.zeros_like(rows[0])
    for r in range(q):
        for h in (-1, 0, 1):
            if (form >> (3 * r + h + 1)) & 1:
                acc ^= rot(rows[r], h, N)
    return acc


def next_map(rule, q, N):
    S = 1 << (q * N)
    s = np.arange(S, dtype=np.uint32)
    mask = (1 << N) - 1
    rows = [(s >> np.uint32(N * (q - 1 - r))) & np.uint32(mask) for r in range(q)]
    h, L, Zforms = rule
    out = [rot(rows[0], h, N) & lin(L, rows, N, q)] + [lin(F, rows, N, q) for F in Zforms]
    nxt = np.zeros(S, dtype=np.uint32)
    for r in range(q):
        nxt |= (out[r] & np.uint32(mask)) << np.uint32(N * (q - 1 - r))
    return nxt


def death_time(rule, q, N, cap=40):
    """Worst extinction time, or None if some start never dies."""
    nxt = next_map(rule, q, N)
    x = nxt.copy()
    for t in range(1, cap + 1):
        if not x.any():
            return t
        x = nxt[x]
    g = nxt.copy()
    for _ in range(q * N + 1):
        g = g[g]
    return None if g.any() else cap + 1


def random_rule(rng, q):
    """Z row r may read A rows and Z rows r' < r only, so the linear part on Z
    is nilpotent by construction; forms are sparse so that dying rules are
    not too rare.  This biases the sample towards rules that pass."""
    def sparse(allowed):
        f = 0
        for r in allowed:
            for h in (-1, 0, 1):
                if rng.random() < 0.35:
                    f |= 1 << (3 * r + h + 1)
        return f
    L = sparse(range(q))
    Z = [sparse([0] + list(range(1, r))) for r in range(1, q)]
    return (rng.choice((-1, 0, 1)), L, Z)


def study(q, Nmax, trials, seed):
    rng = random.Random(seed)
    bound = q * q + q - 1
    order = [1, 3, 5, 7, 9, 2, 4, 6, 8, 10]
    order = [N for N in order if N <= Nmax]
    v1 = v2 = pass1 = pass2 = 0
    worst, worst_rule = 0, None
    over = 0
    for _ in range(trials):
        rule = random_rule(rng, q)
        if any(death_time(rule, q, N) is None for N in (1, 2, 3)):
            continue
        times = {}
        for N in order:
            times[N] = death_time(rule, q, N)
            if N == 1 and times[1] is None:
                break
        if len(times) < len(order):
            continue
        dies = {N: times[N] is not None for N in order}
        all_die = all(dies.values())
        if dies.get(2 * q + 1):
            pass1 += 1
            v1 += not all_die
        if q == 3 and dies[1] and dies[3] and dies[5]:
            pass2 += 1
            v2 += not all_die
        if all_die:
            T = max(times.values())
            over += T > bound
            if T > worst:
                worst, worst_rule = T, rule
    print("q=%d, widths 1..%d, %d random rules in the l v = 1 branch (prefiltered at widths 1-3):" % (q, Nmax, trials))
    print("  (1) die at width %d: %d; of those, fail at some other tested width: %d" % (2 * q + 1, pass1, v1))
    if q == 3:
        print("  (2) die at widths 1, 3, 5: %d; of those, fail at some other tested width: %d" % (pass2, v2))
    print("  (3) bound q^2+q-1 = %d; largest worst-case time seen: %d (rule %s); rules over the bound: %d"
          % (bound, worst, worst_rule, over))


def part4(trials=3000, seed=4):
    """Fraction of random q = 3 one-AND rules admitting Codex's hypothesis."""
    rng = random.Random(seed)
    q = 3
    inputs = list(range(1 << (3 * q)))

    def bit(x, r, h):
        return (x >> (3 * r + h + 1)) & 1

    def lf(form, x):
        return bin(form & x).count("1") & 1

    hits1 = hits0 = 0
    for _ in range(trials):
        Lin = [rng.getrandbits(3 * q) for _ in range(q)]
        a, b = rng.getrandbits(3 * q), rng.getrandbits(3 * q)
        v = rng.randrange(1, 1 << q)
        table = []
        for x in inputs:
            g = lf(a, x) & lf(b, x)
            out = 0
            for r in range(q):
                out |= (lf(Lin[r], x) ^ (g & ((v >> r) & 1))) << r
            table.append(out)
        found = None
        for ell in range(1, 1 << q):
            for h in (-1, 0, 1):
                ok = True
                for x in inputs:
                    lo = bin(ell & table[x]).count("1") & 1
                    li = 0
                    for r in range(q):
                        if (ell >> r) & 1:
                            li ^= bit(x, r, h)
                    if lo > li:
                        ok = False
                        break
                if ok:
                    found = bin(ell & v).count("1") & 1
                    break
            if found is not None:
                break
        if found == 1:
            hits1 += 1
        elif found == 0:
            hits0 += 1
    print("part 4: %d random one-AND rules with q = 3: hypothesis holds with l v = 1 for %d, only with l v = 0 for %d"
          % (trials, hits1, hits0))


def roots_needed():
    from math import gcd
    phi = lambda d: sum(1 for k in range(1, d + 1) if gcd(k, d) == 1)
    out = []
    for q in (1, 2, 3, 5, 10, 20, 50, 100):
        tot, W = 0, -1
        while tot < 2 * q + 1:
            W += 2
            tot += phi(W)
        out.append((q, 2 * q + 1, W))
    print("roots: (q, single width 2q+1, smallest W with all odd widths <= W enough):", out)


if __name__ == "__main__":
    roots_needed()
    study(2, 10, 3000, 21)
    study(3, 7, 3000, 31)
    part4()
