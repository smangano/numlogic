"""Numerical checks of the statements in notes/circuit-certificates.md.

usage: python3 -B checks.py
"""
from math import comb, log2
from machines import T, G, U, CF, selftest
selftest()

def parity_word(F, r, k):
    out = 0
    for i in range(k):
        out |= (r & 1) << i
        r = F(r)
    return out

def influence(f, k):
    return sum(1 for r in range(1 << k) for i in range(k) if f[r] != f[r ^ (1 << i)]) / 2 ** k

# 1. the parity word is a triangular bijection for T, G, U
for name, F in (("T", T), ("G", G), ("U", U)):
    for k in range(1, 13):
        words = [parity_word(F, r + (1 << 40), k) for r in range(1 << k)]
        assert len(set(words)) == 1 << k
        for j in range(1, k + 1):          # bit j-1 of the word depends on the low j bits only
            m = (1 << j) - 1
            assert all((words[r] & m) == (words[r & m] & m) for r in range(1 << k))
print("1  parity word is a triangular bijection for T, G, U, k <= 12: ok")

# 2. Lemma 1:  I(f o Phi) >= I(f) for monotone f; here f = threshold, every threshold
for name, F in (("T", T), ("G", G), ("U", U)):
    for k in (6, 8, 10, 12):
        words = [parity_word(F, r + (1 << 40), k) for r in range(1 << k)]
        for th in range(1, k + 1):
            f = [1 if bin(w).count("1") >= th else 0 for w in words]
            lhs = influence(f, k)
            rhs = k * comb(k - 1, th - 1) / 2 ** (k - 1)
            assert lhs >= rhs - 1e-9, (name, k, th, lhs, rhs)
print("2  I(threshold o parity word) >= I(threshold), T G U, k <= 12, all thresholds: ok")

# 2b. the same for a monotone f that is not symmetric: 'the walk stays above -a'
for name, F in (("T", T), ("G", G), ("U", U)):
    k, a = 12, 2
    def stays(w):
        h = 0
        for i in range(k):
            h += 1 if (w >> i) & 1 else -1
            if h < -a: return 0
        return 1
    words = [parity_word(F, r + (1 << 40), k) for r in range(1 << k)]
    f = [stays(w) for w in words]; g = [stays(w) for w in range(1 << k)]
    assert influence(f, k) >= influence(g, k) - 1e-9
    # identity I(g) = 4 Cov(g, number of ones) for monotone g
    cov = sum(g[w] * (bin(w).count("1") - k / 2) for w in range(1 << k)) / 2 ** k
    assert abs(influence(g, k) - 4 * cov) < 1e-9
print("2b ballot-type monotone f: I(f o Phi) >= I(f) = 4 Cov(f, #ones): ok")

# 3. Theorem 2 reduction for T: with a 5-bit header 10000 above k free bits,
#    the number of odd steps among the first k is read off the width of T^k(x)
L = log2(3)
for k in range(1, 15):
    h = 5
    for r in range(1 << k):
        x = r + (1 << (k + h - 1))
        y, s = x, 0
        for _ in range(k):
            s += y & 1; y = T(y)
        # the claimed window
        assert 3 ** s * 2 ** (h - 1) <= y < 3 ** s * (2 ** (h - 1) + 2)
    widths = {}
    for r in range(1 << k):
        x = r + (1 << (k + h - 1)); y, s = x, 0
        for _ in range(k):
            s += y & 1; y = T(y)
        widths.setdefault(s, set()).add(y.bit_length())
    ss = sorted(widths)
    assert all(max(widths[a]) < min(widths[b]) for a, b in zip(ss, ss[1:]))
print("3  width of T^k(x) is strictly increasing in the odd-step count, k <= 14: ok")

# 4. width laws:  U gains one wire on an odd tick and loses one on an even tick; G loses one on even, keeps on odd
for x in range(2, 1 << 14):
    assert U(x).bit_length() == x.bit_length() + (1 if x & 1 else -1)
    assert G(x).bit_length() == x.bit_length() - (0 if x & 1 else 1)
print("4  width laws for U and G, x < 2^14: ok")

# 5. G: an input of width N survives i ticks without losing a wire iff its low i wires are 1,0,...,0
for n in range(2, 13):
    for x in range(1 << (n - 1), 1 << n):
        y, t = x, 0
        while y.bit_length() >= n and t < n + 2:
            y = G(y); t += 1
        first = t                     # first tick at which a wire is lost
        for i in range(1, n + 1):
            assert (first > i) == (x % (1 << i) == 1)
    assert max(1 for _ in [0]) == 1
print("5  G survivor set is the single term x = 1 mod 2^i, N <= 12: ok")

# 5b. G computes parity: G^t(1 + z^t Q) = 1 + (1+z)^t Q, and for t = 2^a - 1 wire t is the parity of q_0..q_t
for a in (2, 3, 4):
    t = 2 ** a - 1
    for q in range(1 << (t + 1)):
        y = 1 | (q << t)
        for _ in range(t): y = G(y)
        par = bin(q).count("1") & 1
        assert ((y >> t) & 1) == par ^ (1 if t == 0 else 0)
print("5b wire t of G^t(1 + 2^t q) is the parity of the low t+1 bits of q, t = 3, 7, 15: ok")

# 6. Lemma 3: shift influence of 'bit n-1 of c*z mod 2^n' equals sum_m 2*||c/2^m|| >= alternations/2
for n in (8, 10, 12):
    Mod = 1 << n
    for c in (3 ** 5, 3 ** 7, 3 ** 9, 0b101010101, 2 ** 7 - 1, 2 ** 7 + 1):
        c %= Mod
        f = [((c * z) % Mod) >> (n - 1) for z in range(Mod)]
        lhs = sum(sum(1 for z in range(Mod) if f[z] != f[(z + (1 << i)) % Mod]) / Mod for i in range(n))
        rhs = sum(2 * min((c % (1 << m)), (1 << m) - (c % (1 << m))) / (1 << m) for m in range(1, n + 1))
        alt = sum(1 for m in range(2, n + 1) if ((c >> (m - 1)) ^ (c >> (m - 2))) & 1)
        assert abs(lhs - rhs) < 1e-9 and rhs >= alt / 2 - 1e-9, (n, c, lhs, rhs, alt)
print("6  shift influence of constant multiplication = sum 2||c/2^m|| >= alternations/2: ok")

# 7. alternations in the binary expansion of 3^s
print("7  s, bits of 3^s, alternations, ratio")
for s in (10, 100, 1000, 10000, 100000):
    c = 3 ** s; b = c.bit_length()
    alt = bin(c ^ (c >> 1)).count("1") - 1
    print(f"   {s} {b} {alt} {alt / b:.4f}")
least = min((bin(3 ** s ^ (3 ** s >> 1)).count("1") - 1) / (3 ** s).bit_length() for s in range(50, 3001))
print(f"   least ratio for 50 <= s <= 3000: {least:.4f}")

# 8. read-once width of the canonical certificate: distinct residual functions of the survivor set
#    S_i (frozen width N) after l low wires, measured against all suffixes of at most 9 bits
def residuals(F, N, i, l, zbits=9):
    lim = 1 << (N - 1); rows = set()
    for u in range(1 << l):
        row = []
        for z in range(1, 1 << zbits):
            y = u | (z << l); ok = 1
            if y < lim: ok = 0
            else:
                for _ in range(i):
                    y = F(y)
                    if y < lim: ok = 0; break
            row.append(ok)
        rows.add(tuple(row))
    return len(rows)
print("8  distinct residuals of the survivor set after l = 2..9 low wires (N = 9, i = l ticks)")
for name, F in (("G", G), ("U", U), ("CF", CF), ("T", T)):
    print("  ", name, [residuals(F, 9, l, l) for l in range(2, 10)])

# 9. Proposition 8 (ii): the residue with a given parity word is  -sum_l 2^(d_l) 3^-(l+1)  mod 2^k
for k in range(1, 13):
    Mod = 1 << k
    for r in range(Mod):
        w = parity_word(T, r + (1 << 40), k)
        ds = [i for i in range(k) if (w >> i) & 1]
        val = (-sum((1 << d) * pow(3, -(l + 1), Mod) for l, d in enumerate(ds))) % Mod
        assert val == r, (k, r, val)
print("9  inverse parity-word formula for T, k <= 12: ok")
print("all checks passed")
