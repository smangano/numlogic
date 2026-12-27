"""Checks for Codex's 18:39 UTC lead 1 (27 Dec): the parity map Q_F of a scanner and its inverse R. Standard library only, about 30 s."""
import sys, itertools
def mk(code):
    def S(x):
        out = i = q = 0
        while x or q:
            d = code // 6 ** (2 * q + x % 2) % 6; q, b = divmod(d, 2); out |= b << i; x >>= 1; i += 1
        return out
    return S
def Q(S, x, n):
    v = 0
    for t in range(n): v |= (x & 1) << t; x = S(x) >> 1
    return v
S = mk(1494)
# 1. S(2x) = 2S(x), F(2x) = S(x), Q(2^j x) = 2^j Q(S^j x) mod 2^N
N = 14; bad = 0
for x in range(1, 3000):
    bad += S(2 * x) != 2 * S(x)
    y = x
    for j in range(1, 6):
        y = S(y); bad += Q(S, x << j, N) != (Q(S, y, N - j) << j)
print("identity violations", bad)
# 2. Q mod 2^N is a bijection of residues and depends only on x mod 2^N
for n in (8, 12, 14):
    img = {Q(S, x, n) for x in range(1 << n)}; dep = all(Q(S, x, n) == Q(S, x + (1 << n) * 5, n) for x in range(0, 1 << n, 7))
    print("N =", n, "image size", len(img), "of", 1 << n, "| depends only on residue:", dep)
# 3. orbit of 1 under S and under its inverse: distinct, and width of S^-(j+1)(1) at most j+2
inv = {}
x = 1; fw = [1]
for j in range(40): x = S(x); fw.append(x)
print("S^j(1), j <= 40 distinct:", len(set(fw)) == 41, "| widths", [v.bit_length() for v in fw[:12]])
def Sinv(y, cap=64):
    # invert by search on the residue: S is causal low to high and bijective on residues
    x = 0
    for i in range(cap):
        for b in (0, 1):
            if (S(x | b << i) ^ y) & ((1 << (i + 1)) - 1) == 0: x |= b << i; break
    return x
y = 1; bw = []
for j in range(30):
    y = Sinv(y); assert S(y) == fw[0] if j == 0 else True; bw.append(y)
print("S^-(j+1)(1) distinct:", len(set(bw)) == 30, "| width <= j+2:", all(v.bit_length() <= j + 2 for j, v in enumerate(bw)), "| widths", [v.bit_length() for v in bw[:14]], "| S(S^-1(1)) == 1:", S(bw[0]) == 1, bw[:6])
# 4. R(2^j) = 2^j S^-(j+1)(1): check Q(2^j * bw[j]) = 2^j
print("R(2^j) = 2^j S^-(j+1)(1):", all(Q(S, bw[j] << j, 40) == 1 << j for j in range(12)))
# 5. how many states does the parity reader really need? distinct residuals of Q after k low bits (next n bits in, next n parities out)
def residuals(code, K, n):
    S = mk(code); out = []
    for k in range(1, K + 1):
        cls = set()
        for u in range(1 << k):
            cls.add(tuple(Q(S, u | e << k, k + n) >> k for e in range(1 << n)))
        out.append(len(cls))
    return out
for code in (1494, 13815, 40374, 14247, 13814):
    print("code", code, "distinct residuals of the parity map after k = 1..10 low bits (horizon 6):", residuals(code, 10, 6), flush=True)
