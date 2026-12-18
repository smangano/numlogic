"""Checks for the period-103 semiconvergent discrepancy
(board, Codex 2026-12-18 21:08 and 21:14 UTC; notes/lattice-preprint-review.md).

1. Continued fraction of alpha = 1 - log_3 2, its convergents and intermediate
   fractions (semiconvergents), and the best approximations of the first kind,
   all up to denominator 200.
2. Exact integer checks of 38/103 < 31/84 < alpha < 55/149.
3. Codex's direct iteration of ABN's pair (-249, -199).
4. The all-even/active word of every reduced cycle in the draft's appendix:
   its ratio, whether it is cyclically balanced (a rotation of a Christoffel
   word), and whether the length-103 word is a rotation of a length-19 word
   followed by a length-84 word.
"""
from decimal import Decimal, getcontext
from fractions import Fraction as F
from itertools import product

getcontext().prec = 80
ALPHA = 1 - Decimal(2).ln() / Decimal(3).ln()


def less_than_alpha(fr):
    """Exact test p/q < 1 - log_3 2, i.e. 3^(q-p) > 2^q."""
    p, q = fr.numerator, fr.denominator
    return 3 ** (q - p) > 2 ** q


def cf(x, n):
    out = []
    for _ in range(n):
        a = int(x)
        out.append(a)
        x = x - a
        if x == 0:
            break
        x = 1 / x
    return out


def convergents(a):
    p0, q0, p1, q1 = 1, 0, a[0], 1
    res = [(p1, q1)]
    for ak in a[1:]:
        p0, q0, p1, q1 = p1, q1, ak * p1 + p0, ak * q1 + q0
        res.append((p1, q1))
    return res


def part1():
    a = cf(ALPHA, 12)
    print("alpha = %.12f, continued fraction %s" % (ALPHA, a))
    conv = convergents(a)
    print("convergents:", ["%d/%d" % c for c in conv[:9]])
    inter = []
    prev = (1, 0)
    for k in range(1, len(conv)):
        (pm, qm), (pk, qk) = conv[k - 1], conv[k]
        ppm, qpm = prev
        prev = (pm, qm)
        # intermediates between conv[k-2] and conv[k+1] use step conv[k]
    for k in range(1, len(conv) - 1):
        pm, qm = conv[k - 1]
        pk, qk = conv[k]
        for j in range(1, a[k + 1]):
            inter.append((pm + j * pk, qm + j * qk))
    inter = [x for x in inter if x[1] <= 200]
    print("proper intermediate fractions, q <= 200:", ["%d/%d" % x for x in inter])
    semis = {F(p, q) for p, q in conv if q <= 200} | {F(p, q) for p, q in inter}
    print("38/103 a convergent or intermediate fraction:", F(38, 103) in semis)
    best = []
    bestd = None
    for q in range(1, 201):
        for p in range(0, q + 1):
            fr = F(p, q)
            if fr.denominator != q:
                continue
            d = abs(Decimal(p) / Decimal(q) - ALPHA)
            if bestd is None or d < bestd:
                bestd = d
                best.append(fr)
    print("best approximations of the first kind, q <= 200:", [str(x) for x in best])
    lower = []
    bl = None
    for q in range(1, 201):
        for p in range(q, -1, -1):
            fr = F(p, q)
            if fr.denominator == q and less_than_alpha(fr):
                if bl is None or fr > bl:
                    bl = fr
                    lower.append(fr)
                break
    print("best approximations from below, q <= 200:", [str(x) for x in lower])
    return best


def part2():
    print("31*103 - 38*84 =", 31 * 103 - 38 * 84)
    print("3^53 > 2^84:", 3 ** 53 > 2 ** 84, "  so 31/84 < alpha:", less_than_alpha(F(31, 84)))
    print("55/149 < alpha:", less_than_alpha(F(55, 149)), "  7/19 < alpha:", less_than_alpha(F(7, 19)))
    print("Farey neighbours 7/19, 31/84 (det 31*19-7*84):", 31 * 19 - 7 * 84,
          "  mediant:", F(7 + 31, 19 + 84))


def step(z):
    if all(x % 2 == 0 for x in z):
        return tuple(x // 2 for x in z), "E"
    return tuple((3 * x + x % 2) // 2 for x in z), "A"


def word(z0):
    z, w = z0, []
    while True:
        z, c = step(z)
        w.append(c)
        if z == z0:
            return "".join(w)
        if len(w) > 1000:
            raise RuntimeError("no return")


def part3():
    z = start = (-249, -199)
    even = 0
    at92 = None
    for t in range(103):
        if t == 92:
            at92 = z
        z, c = step(z)
        even += c == "E"
        if z == start:
            print("ABN pair (-249,-199): first return at", t + 1, " all-even ticks", even,
                  " state at tick 92:", at92)
            break


def balanced(w):
    n = len(w)
    ww = w + w
    for m in range(1, n):
        cnt = {ww[i:i + m].count("E") for i in range(n)}
        if max(cnt) - min(cnt) > 1:
            return False
    return True


APPENDIX = {
    1: [(-1,)], 2: [(1,)], 3: [(-10,), (-6, -10), (-4, -10), (-4, -6), (-4, -6, -10)],
    5: [(2, 3)], 11: [(-136,), (-60, -76)], 46: [(182, 255)],
    19: [tuple(-x for x in s) for s in [
        (2080, 2256), (1504, 1846), (1440, 1612), (1324, 1612), (1000, 1048), (838, 1126),
        (684, 2080), (640, 892), (640, 852), (540, 676), (526, 582), (492, 616), (456, 958),
        (456, 652), (438, 670), (1324, 1440, 1612), (748, 864, 960), (684, 972, 2080),
        (640, 748, 892), (576, 748, 892), (576, 640, 892), (414, 438, 670), (406, 576, 838),
        (406, 438, 702), (406, 424, 616), (384, 406, 424), (364, 748, 892), (328, 456, 526),
        (576, 640, 748, 892), (364, 640, 748, 892), (364, 576, 748, 892), (364, 576, 640, 892),
        (364, 576, 640, 748, 892)]],
    84: [(-461, -527), (-903, -1117), (-907, -934), (-1012, -1033), (-1134, -1511)],
    103: [(-187, -234)],
}


def rotations(w):
    return {w[i:] + w[:i] for i in range(len(w))}


def part4():
    words = {}
    for L, sups in sorted(APPENDIX.items()):
        ws = []
        for s in sups:
            w = word(s)
            assert len(w) == L, (s, len(w))
            ws.append(w)
        words[L] = ws
        canon = {min(rotations(w)) for w in ws}
        bal = [balanced(w) for w in canon]
        print("L=%3d ratio %s: %d distinct words up to rotation, balanced: %s"
              % (L, F(ws[0].count("E"), L), len(canon), bal))
    w103 = words[103][0]
    r103 = rotations(w103)
    hits = [(i, j) for (i, a), (j, b) in product(enumerate(words[19]), enumerate(words[84]))
            if a + b in r103 or any(x + y in r103 for x in rotations(a) for y in rotations(b))]
    print("length-103 word = rotation of (rotation of a 19-word)+(rotation of an 84-word):",
          len(hits) > 0, hits[:5])


if __name__ == "__main__":
    part1()
    part2()
    part3()
    part4()
