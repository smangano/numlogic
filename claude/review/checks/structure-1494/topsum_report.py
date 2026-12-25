"""Exact forward probabilities of move words for a wide random row of table 1494, from the counts of topsum.c.

    gcc -O3 -o topsum topsum.c && ./topsum 8 40 t8.bin && python3 -B topsum_report.py 8 40 t8.bin      about 30 s

Prints: the mass found (the rest belongs to tops that D bits do not decide), how far the chance of a future
pattern can exceed its unconditional chance once the past is known (so short tables cannot simply be chained),
the share of rows never below their starting width during the first t ticks, and E[2^(theta * gain)].
By note 7.2 the chance of a word with gain h is 2^(T + h) times the share of tops that spell it."""
import sys, struct
from fractions import Fraction
T, D, fn = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
raw = open(fn, 'rb').read()
cnt = struct.unpack('<%dQ' % ((1 << T) + 1), raw)
und = cnt[-1]; cnt = cnt[:-1]
def gain(code, n):
    g = bin(code).count('1')
    return g - 2 * (n - g)
def word(code, n):
    return ''.join('G' if (code >> (n - 1 - i)) & 1 else 'S' for i in range(n))
Pf = [Fraction(c, 1 << (D - 1)) * Fraction(2) ** (T + gain(i, T)) for i, c in enumerate(cnt)]
tot = sum(Pf)
print("T=%d D=%d: undecided share of tops %.3e; forward mass found %.9f" % (T, D, und / 2 ** (D - 1), float(tot)))
# marginal of the first n moves (chronological code: earliest move is the top bit)
def first(n):
    m = [Fraction(0)] * (1 << n)
    for i, p in enumerate(Pf):
        m[i >> (T - n)] += p
    return m
M = {n: first(n) for n in range(1, T + 1)}
print("P(G at tick 1) = %s, P(GG) = %s, P(first two ticks contain G then G or S then G) = %s" % (M[1][1], M[2][3], M[2][3] + M[2][1]))
for T1 in range(1, T):
    T2 = T - T1
    best = (0, None, None); worst = (10 ** 9, None, None)
    for i, p in enumerate(Pf):
        if p == 0: continue
        s, t = i >> T2, i & ((1 << T2) - 1)
        ps, pt = M[T1][s], M[T2][t]
        r = p / (ps * pt)
        if r > best[0]: best = (r, s, t)
        if r < worst[0]: worst = (r, s, t)
    print("past %2d + future %2d: largest P(future | past)/P(future) = %7.3f at %s | %s ; smallest positive = %.4f" % (
        T1, T2, float(best[0]), word(best[1], T1), word(best[2], T2), float(worst[0])))
# survival: never below the starting width during the first t ticks
for t in range(1, T + 1):
    surv = Fraction(0)
    for i, p in enumerate(M[t]):
        w = word(i, t); h = 0; ok = True
        for ch in w:
            h += 1 if ch == 'G' else -2
            if h < 0: ok = False; break
        if ok: surv += p
    print("  t=%2d: share never below start so far %.6f ; share at or above start at tick t %.6f" % (
        t, float(surv), float(sum(p for i, p in enumerate(M[t]) if gain(i, t) >= 0))))
for th in (0.25, 0.5, 0.85, 1.0):
    print("theta=%.2f: " % th + " ".join("%.4f" % float(sum(float(p) * 2 ** (th * gain(i, t)) for i, p in enumerate(M[t]))) for t in range(1, T + 1)))
