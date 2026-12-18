"""Checks for paper/hardness-map.md.  Exact integer arithmetic, a few seconds.

1. Sign barrier: w = 0 and w = -1 are fixed points of the aligned-pair
   system 8w' = 9w + e, e in {0,1}, and -7 -> -5 -> -7 is the matching
   Collatz cycle on negative integers.
2. Trace lemma: a De Bruijn walk x_{t+1} = (T(x_t) + c_t Q/2) mod Q is the
   orbit of one integer X = x_0 (mod Q), with x_t = T^t(X) mod Q and
   c_t = bit k of T^t(X).  Conversely every X gives a walk.
3. Integrality predicate: I_k(m) = parity of T^k(M), M the integer in
   [0,2^k) with parity prefix m.  A 0/1 sequence is the parity sequence of
   a nonnegative integer iff it obeys p_k = I_k(p_0..p_{k-1}) from some k on.
4. Window form: the endpoint of a walk of n ticks is the block of k binary
   digits of 3^s X + C_n at height n.
5. Mahler's problem in integer form: if xi is a Z-number, its integer
   parts follow g -> ceil(3g/2) and never meet 3 mod 4.  Checked as: the
   exact interval of admissible fractional parts dies no later than one
   step after the orbit of g first meets 3 mod 4.
6. Ladder: an aligned-pair path never meets 1 mod 8 under w -> ceil(9w/8).
"""
import random
from fractions import Fraction

def T(x):
    return x // 2 if x % 2 == 0 else (3 * x + 1) // 2

def sign_barrier():
    for w in (0, -1):
        nxt = [(9 * w + e) // 8 for e in (0, 1) if (9 * w + e) % 8 == 0]
        assert nxt == [w], (w, nxt)
    y = -7
    assert (3 * y + 1) // 4 == -5 and (3 * -5 + 1) // 2 == -7
    assert (y + 5) // 2 == -1
    # residues of -1 survive every depth: -1 lies in the 2-adic set
    for n in range(1, 12):
        w = (-1) % 8 ** n
        for _ in range(n):
            ok = [e for e in (0, 1) if (9 * w + e) % 8 == 0]
            assert ok
            w = (9 * w + ok[0]) // 8
    # positive seeds below 8^7: longest survival
    best = 0
    for w0 in range(3, 8 ** 5):
        w, n = w0, 0
        while w % 8 in (0, 7):
            w = (9 * w + (1 if w % 8 == 7 else 0)) // 8
            n += 1
        best = max(best, n)
    print("1. sign barrier: w=0,-1 fixed; -7 -> -5 -> -7; longest life of a seed 3 <= w < 8^5:", best)

def trace_lemma(trials=4000):
    rnd = random.Random(1)
    for _ in range(trials):
        k = rnd.randint(3, 40)
        Q = 1 << k
        n = rnd.randint(1, 3 * k)
        # walk -> integer
        x = rnd.randrange(Q)
        cs = [rnd.randint(0, 1) for _ in range(n)]
        xs = [x]
        for c in cs:
            xs.append((T(xs[-1]) + c * (Q // 2)) % Q)
        # find X by lifting one bit at a time
        X = x
        for t in range(n):
            # choose bit k+t of X so that the walk is followed up to t+1
            for b in (0, 1):
                Y = X + (b << (k + t))
                Z = Y
                for _ in range(t + 1):
                    Z = T(Z)
                if Z % Q == xs[t + 1]:
                    X = Y
                    break
            else:
                raise AssertionError("no lift")
        Z = X
        for t in range(n):
            assert Z % Q == xs[t]
            assert (Z >> k) & 1 == cs[t], (k, t)
            Z = T(Z)
        assert Z % Q == xs[n]
    print("2. trace lemma: x_t = T^t(X) mod 2^k and c_t = bit k of T^t(X) in", trials, "random walks")

def parity_prefix_int(m):
    """the integer in [0,2^k) whose first k parities are m"""
    k = len(m)
    M = 0
    for i in range(k):
        Z = M
        for _ in range(i):
            Z = T(Z)
        if Z % 2 != m[i]:
            M += 1 << i
    return M

def integrality(trials=300):
    rnd = random.Random(2)
    for _ in range(trials):
        X = rnd.randrange(1, 1 << 20)
        p, Z = [], X
        for _ in range(60):
            p.append(Z % 2)
            Z = T(Z)
        for k in range(1, 50):
            M = parity_prefix_int(p[:k])
            Z = M
            for _ in range(k):
                Z = T(Z)
            if X < (1 << k):
                assert M == X and Z % 2 == p[k]
    # a sequence that is not an integer's fails the rule infinitely often:
    # the parity sequence of the 2-adic integer -1/3 (word 1 0 0 0 ...)? use 1/3: fixed pattern
    fails = 0
    p = [1] + [1, 0] * 40          # parity sequence of the 2-adic point 1/3-type word
    for k in range(1, 60):
        M = parity_prefix_int(p[:k])
        Z = M
        for _ in range(k):
            Z = T(Z)
        fails += (Z % 2 != p[k])
    print("3. integrality predicate: rule holds from k > log2 X on for", trials,
          "integers; the word 1(10)^40 breaks it at", fails, "of 59 places")

def window(trials=3000):
    rnd = random.Random(3)
    for _ in range(trials):
        k = rnd.randint(3, 30)
        Q = 1 << k
        n = rnd.randint(1, 3 * k)
        X = rnd.randrange(1 << (k + n))
        par, Z = [], X
        for _ in range(n):
            par.append(Z % 2)
            Z = T(Z)
        s = sum(par)
        C, j = 0, 0
        for i in range(n):
            if par[i]:
                C += 3 ** (s - 1 - j) * 2 ** i
                j += 1
        V = 3 ** s * X + C
        assert V % (1 << n) == 0 and V >> n == Z
        assert (V >> n) % Q == Z % Q
    print("4. window form: T^n(X) mod 2^k = digits n..n+k-1 of 3^s X + C_n in", trials, "trials")

def mahler(limit=20000, nmax=60):
    worst = worst4 = 0
    for g0 in range(1, limit):
        g, lo, hi, a = g0, Fraction(0), Fraction(1, 2), 0
        while a < nmax:
            if g % 2 == 0:
                hi = min(hi, Fraction(1, 3))
            else:
                lo = max(lo, Fraction(1, 3))
            if lo >= hi:
                break
            if g % 2 == 0:
                lo, hi, g = lo * 3 / 2, hi * 3 / 2, 3 * g // 2
            else:
                lo, hi, g = lo * 3 / 2 - Fraction(1, 2), hi * 3 / 2 - Fraction(1, 2), (3 * g + 1) // 2
            a += 1
        g, b = g0, 0
        while b < nmax and g % 4 != 3:
            g = (3 * g + 1) // 2 if g % 2 else 3 * g // 2
            b += 1
        assert a <= b + 1, (g0, a, b)
        worst = max(worst, a)
        worst4 = max(worst4, b)
    print("5. Mahler: admissible interval dies within one step of the first visit to 3 mod 4,"
          " g <", limit, "; longest admissible life", worst,
          "; longest life avoiding 3 mod 4:", worst4)

def ladder(limit=8 ** 6):
    for w0 in range(3, limit):
        w = w0
        while w % 8 in (0, 7):
            y = 2 * w - 5            # the Collatz side: two Syracuse steps
            a = (3 * y + 1) // 2
            v1 = 1
            while a % 2 == 0:
                a //= 2; v1 += 1
            b = (3 * a + 1) // 2
            v2 = 1
            while b % 2 == 0:
                b //= 2; v2 += 1
            assert (v1, v2) in ((1, 2), (2, 1))
            assert b == 2 * ((9 * w + (1 if w % 8 == 7 else 0)) // 8) - 5
            nxt = -(-9 * w // 8)
            assert nxt == (9 * w + (1 if w % 8 == 7 else 0)) // 8
            w = nxt
    print("6. ladder: aligned steps are two Syracuse steps of y = 2w-5 with gaps (1,2) or (2,1),"
          " and ceiling steps that avoid 1 mod 8, seeds <", limit)

sign_barrier(); trace_lemma(); integrality(); window(); mahler(); ladder()
