"""Independent checks of the permanent-block structure for 13814 (board
2026-12-23 02:56 to 03:10 UTC, PR 49).

  A  the block identities for P, V, W on arbitrary high parts
  B  low windows that can avoid the base block P forever
  C  width across one, two and three extensions from ARBITRARY (phase, remainder)
"""
import sys
sys.path.insert(0, "claude/machines")
from show import dec, step

T = dec(13814, 3)
F = lambda x: step(T, 3, x)
P, V, W = (29, 10, 23, 9, 20, 27), (23, 9, 21, 26, 29, 11), (15, 21, 27, 29, 11, 23)
END = (3, 5, 11, 13, 3, 3)
q = (0, 1, 0, 1, 1, 1)
G = lambda r, u: F(u ^ r)            # G_A = F, G_B(u) = F(u xor 1)

# A
bad = 0
for i in range(6):
    for u in range(1 << 13):
        if F(P[i] + 32 * u) != P[(i + 1) % 6] + 32 * G(q[i], u): bad += 1
        for Z, d in ((V, 2), (W, 3)):
            j = (i + d) % 6
            if G(q[i], Z[i] + 32 * u) != Z[(i + 1) % 6] + 32 * G(q[j], u): bad += 1
print("A  block identity failures (P, V, W; all phases; u below 2^13):", bad)

# B
print("B  k | low k-bit windows with an infinite path that never shows P in the low five bits")
for k in range(5, 21):
    m = (1 << k) - 1
    nxt = {r: {F(r | b << k) & m for b in (0, 1)} for r in range(1 << k) if r % 32 not in P}
    A = set(nxt)
    while True:
        B = {r for r in A if nxt[r] & A}
        if B == A: break
        A = B
    print("  ", k, len(A), sorted(A)[:6] if len(A) <= 6 else "")

# C
def run(i, u, cap=5000):
    """Widths of the remainder just after each of the next extensions; ticks used; how it ended."""
    out, t = [], 0
    while len(out) < 3:
        if u < 2 or u == END[i]: return out, t, "end"
        r = u % 32
        if r == V[i]: i, u = (i + 2) % 6, u >> 5; out.append((u.bit_length(), t))
        elif r == W[i]: i, u = (i + 3) % 6, u >> 5; out.append((u.bit_length(), t))
        else:
            u, i, t = G(q[i], u), (i + 1) % 6, t + 1
            if t > cap: return out, t, "cap"
    return out, t, "three"

NB = 17
fail = [0, 0, 0]; tot = [0, 0, 0]; least = [99, 99, 99]; wit = [None] * 3; caps = 0; ends = 0; slow = (0, None)
for i in range(6):
    for u in range(1 << NB):
        out, t, how = run(i, u)
        if how == "cap": caps += 1
        if how == "end": ends += 1
        if t > slow[0] and how != "cap": slow = (t, (i, u))
        w0 = u.bit_length()
        for n, (w, _) in enumerate(out):
            tot[n] += 1; margin = w0 - w
            if margin <= 0: fail[n] += 1
            if margin < least[n]: least[n] = margin; wit[n] = (i, u)
print("C  every phase, every remainder below 2^%d, taken as the cut" % NB)
print("   runs hitting the 5,000-tick cap:", caps, "| ended before three extensions:", ends, "| slowest:", slow)
for n in range(3):
    print("   after", n + 1, "extension(s): comparisons", tot[n], "| width not smaller:", fail[n],
          "| least width loss:", least[n], "at (phase, remainder)", wit[n])

# B, continued: are the avoiding windows the truncations of fixed 2-adic numbers?
def avoid(k):
    m = (1 << k) - 1
    nxt = {r: {F(r | b << k) & m for b in (0, 1)} for r in range(1 << k) if r % 32 not in P}
    A = set(nxt)
    while True:
        B = {r for r in A if nxt[r] & A}
        if B == A: return A, nxt
        A = B
A12, _ = avoid(12); A18, n18 = avoid(18)
print("B  avoiding windows at 18 bits reduce to those at 12 bits:", {r & 4095 for r in A18} == A12, "and one to one:", len({r & 4095 for r in A18}) == len(A18))
print("   as 18-bit strings, low bit at the right:")
for r in sorted(A18): print("     ", format(r, "018b"), "->", sorted(format(s, "018b") for s in n18[r] & A18))

# C, continued: which starts break three-extension descent?
tz = lambda u: (u & -u).bit_length() - 1 if u else 0
hist = {}; odd_fail = []
for i in range(6):
    for u in range(1 << NB):
        out, t, how = run(i, u)
        if len(out) == 3 and out[2][0] >= u.bit_length():
            hist[tz(u)] = hist.get(tz(u), 0) + 1
            if tz(u) <= 2: odd_fail.append((i, u))
print("C  three-extension failures by trailing zeros of the starting remainder:", dict(sorted(hist.items())))
print("   failures with at most two trailing zeros:", len(odd_fail), odd_fail[:6])
