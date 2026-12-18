"""forced.py - the forced letter of the low pair graph, three ways.

A pair from x with control a passes through the middle residue M = (T(x) + a*Q/2) mod Q and ends at N = T(M) mod Q.
In parity coordinates the word of N is the word of M shifted by one letter with one new letter u appended.

Claim 1.  u = parity of T^k(M), with M taken as an integer in [0, Q).
Claim 2.  Let the word of M have ones at positions i_0 < ... < i_{s-1}.  Put C = sum_j 3^(s-1-j) 2^(i_j) and let
          h be the unique integer with h = C * 2^(-k) (mod 3^s) and C/2^k <= h < C/2^k + 3^s.  Then T^k(M) = h, so
          u = h mod 2.  Reading the word from its end, C * 2^(-k) mod 3^s is
              2^(-a_1) + 3 * 2^(-a_1-a_2) + ... + 3^(s-1) * 2^(-a_1-...-a_s)  (mod 3^s),
          where a_1 is the distance from the end of the word to its last one and a_2, a_3, ... are the gaps between
          ones going backward.  This is the Syracuse sum of Tao (arXiv 1909.03562, section 1.3).
Also tests the statement "the walk with controls a is T^(2N)(x + 2^k * sum a_i 4^i) mod 2^k", which is FALSE.

  python3 -B forced.py KMIN KMAX
"""
import sys, random
from fractions import Fraction

def T(x): return x // 2 if x % 2 == 0 else (3 * x + 1) // 2
def word(x, k):
    w = []
    for _ in range(k): w.append(x % 2); x = T(x)
    return w, x                      # parities and T^k(x)

def syracuse(w):
    """(residue of the Syracuse sum mod 3^s, s) for a parity word, reading from the end."""
    k = len(w); s = sum(w); mod = 3 ** s; tot = 0; a = 0; j = 0
    for i in range(k - 1, -1, -1):
        a += 1                        # a = distance from the end, counting the letter itself
        if w[i]: tot += 3 ** j * pow(pow(2, a, mod) if mod > 1 else 1, -1, mod) if mod > 1 else 0; j += 1
    return (tot % mod if mod > 1 else 0), s

def check(k, trials=4000, rng=random.Random(1)):
    Q = 1 << k; bad1 = bad2 = bad3 = 0
    for _ in range(trials):
        M = rng.randrange(Q); w, h = word(M, k)
        N = T(M) % Q; wn, _ = word(N, k)
        assert wn[:k - 1] == w[1:]
        u = wn[k - 1]
        bad1 += (u != h % 2)
        s = sum(w); C = sum(3 ** (s - 1 - j) * 2 ** i for j, i in enumerate([i for i in range(k) if w[i]]))
        r, s2 = syracuse(w); assert s2 == s
        lo = Fraction(C, Q); mod = 3 ** s
        h2 = r + mod * (-((r - lo) // mod))          # least h >= lo with h = r (mod 3^s)
        while h2 - mod >= lo: h2 -= mod
        bad2 += (h2 != h)
    # the false identification: controls as base-4 digits of the high part under plain T
    for _ in range(300):
        x = rng.randrange(Q); a = [rng.randrange(2) for _ in range(k)]
        y = x; ok = True
        for c in a:
            if c == 0 and y % 2 == 1 and 3 * y + 1 >= 2 * Q: ok = False; break
            y = T((T(y) + c * (Q // 2)) % Q) % Q
        if not ok: continue
        X = x + Q * sum(c << (2 * i) for i, c in enumerate(a)); z = X
        for _ in range(2 * k): z = T(z)
        bad3 += (z % Q != y)
    return bad1, bad2, bad3

if __name__ == "__main__":
    for k in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
        b1, b2, b3 = check(k)
        print("k=%d  claim 1 failures %d, claim 2 failures %d of 4000;  plain-T digit identification wrong in %d of about 300 walks" % (k, b1, b2, b3))
