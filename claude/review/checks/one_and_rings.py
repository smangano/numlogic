"""Checks for Codex's one-AND ring note (notes/one-and-cutoff.md, board 2026-12-18 10:00 UTC).

Part 1  Codex's 145-cell fixed point for the specialised Ollinger rule.
Part 2  The XOR-only test: for random linear rules with q bits per cell, compare
        "all starts die on the ring of width 2q+1" with "M^q = 0 as a matrix of
        Laurent polynomials" and with death on every width up to a bound.
Part 3  The companion reduction: for random one-AND rules F(X) = M X + v (aX & bX)
        and Codex's scalar system G(Y) = C Y + e_1 ((aP)Y & (bP)Y), compare
        "all starts die" for F and for G on small rings (q = 2 and q = 3).
Part 4  Census for q = 1 (all 512 rules L x + a(x) b(x) on three input bits):
        first failing width up to 14, and for rules that never fail in that
        range a certificate that the rule is identically nilpotent.
Part 5  The algebraic normal forms of elementary rules 30 and 54.

Part 6  Sample for q = 2: random one-AND rules, first failing width up to 7.

Rows are elements of F_2[u]/(u^N - 1), stored as N-bit integers.
Imports nothing from the repository.
"""
import random
from itertools import product


# ---------- ring arithmetic ----------
def rot(x, k, N):
    k %= N
    return ((x << k) | (x >> (N - k))) & ((1 << N) - 1) if k else x


def mul(p, x, N):
    """p is a dict offset -> 1 (a Laurent polynomial); x a row."""
    r = 0
    for h in p:
        r ^= rot(x, h, N)
    return r


def padd(p, q):
    r = dict(p)
    for h in q:
        if h in r:
            del r[h]
        else:
            r[h] = 1
    return r


def pmul(p, q):
    r = {}
    for h in p:
        for k in q:
            if h + k in r:
                del r[h + k]
            else:
                r[h + k] = 1
    return r


def rand_poly(rng):
    return {h: 1 for h in (-1, 0, 1) if rng.getrandbits(1)}


# ---------- dynamics ----------
def all_die(step, nbits):
    """True if every start reaches zero.  step maps int state -> int state."""
    status = bytearray(1 << nbits)          # 0 unknown, 1 dies, 2 on stack, 3 lives
    status[0] = 1
    for s in range(1, 1 << nbits):
        if status[s]:
            continue
        path = []
        x = s
        while status[x] == 0:
            status[x] = 2
            path.append(x)
            x = step(x)
        verdict = 1 if status[x] == 1 else 3
        for y in path:
            status[y] = verdict
        if verdict == 3:
            return False
    return True


def pack(rows, N):
    s = 0
    for r in rows:
        s = (s << N) | r
    return s


def unpack(s, q, N):
    mask = (1 << N) - 1
    return [(s >> (N * (q - 1 - i))) & mask for i in range(q)]


def make_F(M, v, a, b, q, N):
    def step(s):
        X = unpack(s, q, N)
        aX = bX = 0
        for j in range(q):
            aX ^= mul(a[j], X[j], N)
            bX ^= mul(b[j], X[j], N)
        g = aX & bX
        out = []
        for i in range(q):
            r = g if v[i] else 0
            for j in range(q):
                r ^= mul(M[i][j], X[j], N)
            out.append(r)
        return pack(out, N)
    return step


# ---------- part 1 ----------
def part1():
    ones = {0, 72}

    def step(i):
        def x(h):
            return (i + h) % 145 in ones
        return ((x(-72) ^ x(-58)) & (x(0) ^ x(12))) ^ ((x(-73) ^ x(-61)) & (x(0) ^ x(14)))
    print("part 1: 145-cell pattern {0,72} is a fixed point:", {i for i in range(145) if step(i)} == ones)


# ---------- part 2 ----------
def matpow_zero(M, q):
    P = M
    for _ in range(q - 1):
        P = [[{} for _ in range(q)] for _ in range(q)] if False else \
            [[_sum(pmul(P[i][k], M[k][j]) for k in range(q)) for j in range(q)] for i in range(q)]
    return all(not P[i][j] for i in range(q) for j in range(q))


def _sum(ps):
    r = {}
    for p in ps:
        r = padd(r, p)
    return r


def part2(trials=400):
    rng = random.Random(2)
    mism = nil = 0
    for _ in range(trials):
        q = rng.choice((1, 2, 3))
        M = [[rand_poly(rng) if rng.random() < 0.6 else {} for _ in range(q)] for _ in range(q)]
        zero = [0] * q
        N0 = 2 * q + 1
        test = all_die(make_F(M, zero, [{}] * q, [{}] * q, q, N0), q * N0)
        ident = matpow_zero(M, q)
        others = all(all_die(make_F(M, zero, [{}] * q, [{}] * q, q, N), q * N) for N in range(1, 6))
        nil += ident
        mism += not (test == ident == others)
    print("part 2: %d random linear rules, %d nilpotent; disagreements between the width 2q+1 test, "
          "M^q = 0, and widths 1 to 5: %d" % (trials, nil, mism))


# ---------- part 3 ----------
def charpoly(M, q):
    """Coefficients d_1..d_q of det(zI - M) over a commutative ring of characteristic 2."""
    if q == 2:
        return [padd(M[0][0], M[1][1]),
                padd(pmul(M[0][0], M[1][1]), pmul(M[0][1], M[1][0]))]
    tr = _sum([M[0][0], M[1][1], M[2][2]])

    def m2(i, j):
        return padd(pmul(M[i][i], M[j][j]), pmul(M[i][j], M[j][i]))
    d2 = _sum([m2(0, 1), m2(0, 2), m2(1, 2)])
    det = _sum([pmul(M[0][s[0]], pmul(M[1][s[1]], M[2][s[2]]))
                for s in ((0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0))])
    return [tr, d2, det]


def part3(trials=300):
    rng = random.Random(3)
    agree = disagree = dying = 0
    for _ in range(trials):
        q = rng.choice((2, 2, 3))
        N = rng.choice((2, 3, 4, 5)) if q == 2 else rng.choice((2, 3, 4))
        M = [[rand_poly(rng) if rng.random() < 0.5 else {} for _ in range(q)] for _ in range(q)]
        v = [rng.getrandbits(1) for _ in range(q)]
        a = [rand_poly(rng) if rng.random() < 0.6 else {} for _ in range(q)]
        b = [rand_poly(rng) if rng.random() < 0.6 else {} for _ in range(q)]
        d = charpoly(M, q)
        cols = [[({0: 1} if v[i] else {}) for i in range(q)]]
        for j in range(1, q):
            prev = cols[-1]
            cols.append([padd(_sum(pmul(M[i][k], prev[k]) for k in range(q)),
                              pmul(d[j - 1], {0: 1} if v[i] else {})) for i in range(q)])
        aP = [_sum(pmul(a[i], cols[j][i]) for i in range(q)) for j in range(q)]
        bP = [_sum(pmul(b[i], cols[j][i]) for i in range(q)) for j in range(q)]
        C = [[{} for _ in range(q)] for _ in range(q)]
        for j in range(q):
            C[0][j] = d[j]
        for i in range(1, q):
            C[i][i - 1] = {0: 1}
        e1 = [1] + [0] * (q - 1)
        fF = all_die(make_F(M, v, a, b, q, N), q * N)
        fG = all_die(make_F(C, e1, aP, bP, q, N), q * N)
        agree += fF == fG
        disagree += fF != fG
        dying += fF
    print("part 3: %d random one-AND rules (q = 2, 3; widths 2 to 5): F and G agree on 'all starts die' in %d, "
          "disagree in %d; %d of the rules die" % (trials, agree, disagree, dying))


# ---------- part 4 ----------
def part4(maxN=14):
    lin = lambda coeffs, l, c, r: (coeffs[0] & l) ^ (coeffs[1] & c) ^ (coeffs[2] & r)
    seen = {}
    for L in product((0, 1), repeat=3):
        for a in product((0, 1), repeat=3):
            for b in product((0, 1), repeat=3):
                table = tuple(lin(L, l, c, r) ^ (lin(a, l, c, r) & lin(b, l, c, r))
                              for l, c, r in product((0, 1), repeat=3))
                seen.setdefault(table, (L, a, b))
    first = {}
    never = []
    for table in seen:
        def step_factory(N):
            def step(s):
                out = 0
                for i in range(N):
                    l = (s >> ((i + 1) % N)) & 1
                    c = (s >> i) & 1
                    r = (s >> ((i - 1) % N)) & 1
                    out |= table[(l << 2) | (c << 1) | r] << i
                return out
            return step
        fail = None
        for N in range(1, maxN + 1):
            if not all_die(step_factory(N), N):
                fail = N
                break
        if fail is None:
            # certificate: f^T is the zero map on a ring wider than 2T+1
            N = 11
            st = step_factory(N)
            T = max_T = 0
            for s in range(1 << N):
                x, t = s, 0
                while x and t < 5:
                    x = st(x)
                    t += 1
                max_T = max(max_T, t if not x else 99)
            never.append((table, max_T))
        else:
            first[fail] = first.get(fail, 0) + 1
    print("part 4: q = 1: %d distinct rule tables from 512 descriptions" % len(seen))
    print("part 4: first failing width -> number of tables:", dict(sorted(first.items())))
    print("part 4: tables with no failure up to width %d: %d; largest death time on width 11: %s"
          % (maxN, len(never), sorted({t for _, t in never})))


# ---------- part 5 ----------
def part5():
    r30 = all((l ^ c ^ r ^ (c & r)) == ((30 >> ((l << 2) | (c << 1) | r)) & 1)
              for l, c, r in product((0, 1), repeat=3))
    r54 = all((l ^ c ^ r ^ (l & r)) == ((54 >> ((l << 2) | (c << 1) | r)) & 1)
              for l, c, r in product((0, 1), repeat=3))
    print("part 5: rule 30 = l + c + r + c r:", r30, "; rule 54 = l + c + r + l r:", r54)


def part6(trials=1500, maxN=7):
    rng = random.Random(6)
    first, never = {}, 0
    late = []
    for _ in range(trials):
        q = 2
        M = [[rand_poly(rng) if rng.random() < 0.5 else {} for _ in range(q)] for _ in range(q)]
        v = [rng.getrandbits(1) for _ in range(q)]
        a = [rand_poly(rng) if rng.random() < 0.6 else {} for _ in range(q)]
        b = [rand_poly(rng) if rng.random() < 0.6 else {} for _ in range(q)]
        fail = None
        for N in range(1, maxN + 1):
            if not all_die(make_F(M, v, a, b, q, N), q * N):
                fail = N
                break
        if fail is None:
            never += 1
        else:
            first[fail] = first.get(fail, 0) + 1
            if fail >= 5:
                late.append((fail, M, v, a, b))
    print("part 6: q = 2 sample of %d rules: first failing width -> count: %s; no failure up to %d: %d"
          % (trials, dict(sorted(first.items())), maxN, never))
    for item in late[:3]:
        print("part 6: late example (width, M, v, a, b):", item)


if __name__ == "__main__":
    part1()
    part5()
    part2()
    part3()
    part4()
    part6()
