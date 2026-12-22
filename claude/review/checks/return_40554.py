"""Codex's candidate return map for 40554 (board 2026-12-22 09:16 and 09:17 UTC).

Words are read low bit first.  M(n) is n ones, W(a,c) is a ones, a zero,
c ones, D(a,b,c) has two zeros with b ones between them.  Every check
below is a finite enumeration; nothing here is a proof.
"""
import sys
sys.path.insert(0, "claude/machines")
from show import dec, step

T = dec(40554, 3)
F = lambda x: step(T, 3, x)


def num(bits):
    return sum(b << i for i, b in enumerate(bits))


M = lambda n: num([1] * n)
W = lambda a, c: num([1] * a + [0] + [1] * c)
D = lambda a, b, c: num([1] * a + [0] + [1] * b + [0] + [1] * c)


def it(x, t):
    for _ in range(t):
        x = F(x)
    return x


def shape(x):
    """Return ('M',n), ('W',a,c), ('D',a,b,c) or None."""
    runs, n = [], 0
    while x:
        if x & 1:
            n += 1
        else:
            runs.append(n); n = 0
        x >>= 1
    runs.append(n)
    if len(runs) == 1: return ("M", runs[0])
    if len(runs) == 2: return ("W",) + tuple(runs)
    if len(runs) == 3: return ("D",) + tuple(runs)
    return None


def in_D(x):
    s = shape(x)
    return s is not None and (s[0] != "D" or s[2] % 2 == 1)


H = {1: (0, 1, 0), 3: (0, 2, 2), 5: (1, 1, 0)}


def potential(a, c):
    L = a + c
    return L + 2 * H[L % 6][(a % 6) // 2]


def main():
    R = 80
    bad = {}
    def chk(name, ok, wit):
        if not ok: bad.setdefault(name, []).append(wit)
    for c in range(1, R):
        chk("W(0,c)", F(W(0, c)) == (M(c) if c % 2 == 0 else W(c, 1)), c)
        for b in range(1, 60, 2):
            chk("D(0,b,c)", F(D(0, b, c)) == W(b, c + 1), (b, c))
    for a in range(0, R, 2):
        for c in range(1, R, 2):
            chk("six", it(W(a + 6, c), 6) == W(a, c + 6), (a, c))
    for L in range(3, R, 2):
        x = W(0, L)
        chk("r=0", [it(x, i) for i in (1, 2, 3)] == [W(L, 1), W(L - 1, 2), W(L - 2, 2)], L)
    chk("W(0,1) five", it(W(0, 1), 5) == W(0, 1), 1)
    for c in range(1, R, 2):
        x = W(2, c)
        chk("r=2", [it(x, i) for i in (1, 2, 3)] == [D(1, c, 1), D(0, c + 2, 1), W(c + 2, 2)], c)
        x = W(4, c); L = 4 + c
        y, seen = x, []
        for _ in range(12):
            y = F(y); seen.append(y)
        chk("r=4 passes M(L+1), M(L)", M(L + 1) in seen and seen[seen.index(M(L + 1)) + 1] == M(L), c)
    for k, v in sorted(bad.items()): print("FAIL", k, v[:6])
    print("stated rules, parameters below %d: %d rule(s) fail" % (R, len(bad)))

    # the normalized jump: from W(a,c), a in {0,2,4}, c odd, next normalized
    # pair = first later W(a',c') with a' even and c' odd; check Codex's table.
    jb = []
    for a in (0, 2, 4):
        for c in range(1, R, 2):
            L = a + c
            y = W(a, c)
            for t in range(1, 200):
                y = F(y); s = shape(y)
                if s and s[0] == "W" and s[1] % 2 == 0 and s[2] % 2 == 1: break
            want = {0: (L - 3, 3) if L >= 3 else (0, 1), 2: (L - 1, 3), 4: (L - 1, 1)}[a]
            if s[1:] != want: jb.append(((a, c), s, want, t))
    print("normalized jump differs from the proposed table:", len(jb), jb[:8])

    # potential L+2h along normalized words of real orbits
    pb = []
    for a in range(0, 40, 2):
        for c in range(1, 40, 2):
            y, p0 = W(a, c), potential(a, c)
            for _ in range(400):
                y = F(y); s = shape(y)
                if s and s[0] == "W" and s[1] % 2 == 0 and s[2] % 2 == 1:
                    if potential(s[1], s[2]) != p0: pb.append(((a, c), s)); break
    print("L+2h changes along an orbit from a normalized word:", len(pb), pb[:6])

    # entry into the two-zero family after n ticks, and closure
    N = 1 << 16
    e = [x for x in range(1, N) if not in_D(it(x, x.bit_length()))]
    print("seeds below 2^16 not in the family after n ticks:", len(e), e[:6])
    cl = 0
    for a in range(0, 30):
        for b in range(1, 30, 2):
            for c in range(0, 30):
                if not in_D(F(D(a, b, c))): cl += 1
    for a in range(0, 60):
        for c in range(0, 60):
            if not in_D(F(W(a, c))): cl += 1
    print("closure failures on the family (parameters below 30 / 60):", cl)

    # every seed repeats; width gain; which cycles occur
    cyc, gain, norep = {}, 0, []
    for x in range(1 << 14):
        seen, y, t = {}, x, 0
        while y not in seen and t < 4000:
            seen[y] = t; y = F(y); t += 1
            gain = max(gain, y.bit_length() - x.bit_length())
        if y not in seen: norep.append(x); continue
        m = min(k for k, v in seen.items() if v >= seen[y])
        cyc[(m, t - seen[y])] = cyc.get((m, t - seen[y]), 0) + 1
    print("seeds below 2^14 with no repeat in 4000 ticks:", norep[:5])
    print("largest width gain:", gain, " distinct cycles:", len(cyc))
    print("cycle (least element, period): count ->", sorted(cyc.items())[:14])


if __name__ == "__main__":
    main()
