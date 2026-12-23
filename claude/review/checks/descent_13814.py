"""Three-extension width descent for 13814 on real seeds, in Codex's
protocol (board 2026-12-23 03:10 UTC, PR 49), at widths 12 to 19.

Cuts: the remainder just after removing P (first tick whose low five bits
are a base block), then just after each V or W removal.  Compare the
width at every cut with the width three removals later.

  python3 -B claude/review/checks/descent_13814.py LOW HIGH
"""
import sys
sys.path.insert(0, "claude/machines")
from show import dec, step

T = dec(13814, 3)
F = lambda x: step(T, 3, x)
P, V, W = (29, 10, 23, 9, 20, 27), (23, 9, 21, 26, 29, 11), (15, 21, 27, 29, 11, 23)
END = (3, 5, 11, 13, 3, 3)
q = (0, 1, 0, 1, 1, 1)


def cuts(x, cap=4000):
    t = 0
    while x % 32 not in P:
        x, t = F(x), t + 1
        if t > cap or x < 2: return []
    i, u = P.index(x % 32), x >> 5
    out = [(t, i, u)]
    while not (u < 2 or u == END[i]):
        r = u % 32
        if r == V[i]: i, u = (i + 2) % 6, u >> 5; out.append((t, i, u))
        elif r == W[i]: i, u = (i + 3) % 6, u >> 5; out.append((t, i, u))
        else:
            u, i, t = F(u ^ q[i]), (i + 1) % 6, t + 1
            if t > cap: return out
    return out


if __name__ == "__main__":
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    for n in range(lo, hi + 1):
        comps = ties = 0; least = 99; wit = None
        seeds = range(1 << (n - 1), 1 << n)
        for s in seeds:
            c = cuts(s)
            for j in range(len(c) - 3):
                comps += 1; m = c[j][2].bit_length() - c[j + 3][2].bit_length()
                if m <= 0: ties += 1
                if m < least: least, wit = m, (s, c[j:j + 4])
        print(n, "bits | comparisons", comps, "| width not smaller:", ties, "| least loss:", least, "|", wit, flush=True)
