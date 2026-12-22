"""Codex's candidate reduction for 13820 (board 2026-12-22 08:45 UTC).

D = canonical low-first words with at most two zero bits, and an odd number
of ones between them when there are two.
Claim 1: the raw scan (flush included, nothing dropped) of any member of D
         from any of the three states is again in D.
Claim 2: for an n-bit seed the orbit is in D from tick n on.

Run: python3 -B claude/review/checks/two_zeros_13820.py
"""
import sys
sys.path.insert(0, "claude/machines")
from show import dec, step

T = dec(13820, 3)


def raw_from(q, x):
    i = y = 0
    while x >> i or i < x.bit_length() + 6:
        q, o = T[q, (x >> i) & 1]
        y |= o << i
        i += 1
    return y


def inD(y):
    z = [i for i in range(y.bit_length()) if not y >> i & 1]
    return len(z) <= 1 or (len(z) == 2 and (z[1] - z[0] - 1) % 2 == 1)


def members(L):
    """Members of D of length exactly L (top bit 1)."""
    full = (1 << L) - 1
    yield full
    for i in range(L - 1):
        yield full ^ (1 << i)
        for j in range(i + 2, L - 1, 2):
            yield full ^ (1 << i) ^ (1 << j)


def main():
    print("table", {k: T[k] for k in sorted(T)})
    bad = []
    count = 0
    for L in range(0, 61):
        for w in (members(L) if L else [0]):
            for q in range(3):
                count += 1
                if not inD(raw_from(q, w)):
                    bad.append((q, L, bin(w)[2:][::-1]))
    print("claim 1: %d (state, word) cases up to length 60, failures %d %s" % (count, len(bad), bad[:6]))
    late = []
    worst = 0
    for x in range(1 << 16):
        n = x.bit_length()
        y = x
        for t in range(n + 40):
            if t >= n and not inD(y):
                late.append((x, t)); break
            y = step(T, 3, y)
    print("claim 2: seeds below 2^16 with a tick t >= n outside D (40 extra ticks): %d %s" % (len(late), late[:6]))
    # how early does the orbit enter D, and how wide does it get?
    slack = max_gain = 0
    for x in range(1, 1 << 14):
        n = x.bit_length(); y = x; seen = {}; t = 0; mx = n
        while y not in seen:
            seen[y] = t; y = step(T, 3, y); t += 1; mx = max(mx, y.bit_length())
        max_gain = max(max_gain, mx - n)
    print("largest width gain along any orbit from seeds below 2^14: %d bits" % max_gain)
    for n in (8, 12, 16, 20, 24):
        g = 0
        for x in [(1 << n) - 1, (1 << (n - 1)) + 1, 1 << (n - 1), ((1 << n) - 1) ^ 2, int("10" * (n // 2), 2)]:
            y = x; seen = set(); mx = 0
            while y not in seen:
                seen.add(y); y = step(T, 3, y); mx = max(mx, y.bit_length())
            g = max(g, mx - n)
        print("  n=%d: largest gain over five shaped seeds %d" % (n, g))


if __name__ == "__main__":
    main()


# ---- Codex's six-tick law (board 2026-12-22 08:46 UTC) ---------------------

def word(*runs):
    s = "0".join("1" * r for r in runs)
    return int(s[::-1], 2) if s else 0


def six_tick():
    M = lambda n: word(n)
    W = lambda a, c: word(a, c)
    D = lambda a, b, c: word(a, b, c)
    F = lambda y: step(T, 3, y)
    bad = []
    for a in range(7, 80, 2):
        for c in range(1, 80, 2):
            want = [D(a - 1, c, 1), D(a - 2, c + 2, 1), D(a - 3, c + 2, 2), W(a - 4, c + 5), W(a - 5, c + 5), W(a - 6, c + 6)]
            y = W(a, c)
            for k, w in enumerate(want):
                y = F(y)
                if y != w:
                    bad.append(("six", a, c, k + 1)); break
    for c in range(1, 80, 2):
        if F(F(W(1, c))) != W(c + 2, 1): bad.append(("a=1", c))
        y = W(3, c)
        for _ in range(4): y = F(y)
        if y != M(c + 5): bad.append(("a=3", c))
        y = W(5, c)
        for _ in range(6): y = F(y)
        if y != M(c + 6) or F(y) != M(c + 5): bad.append(("a=5", c))
    for m in range(0, 80):
        if F(M(2 * m + 2)) != W(2 * m + 1, 1): bad.append(("M even", m))
    for c in range(0, 80):
        if F(W(0, c)) != M(c + 1): bad.append(("W(0,c)", c))
    for b in range(1, 60, 2):
        for c in range(1, 60):
            want = M(b + 1 + c) if c % 2 == 0 else W(b + 1 + c, 1)
            if F(D(0, b, c)) != want: bad.append(("D(0,b,c)", b, c))
    print("six-tick law and its small cases, parameters below 80: failures %d %s" % (len(bad), bad[:8]))
    ret = [k for k in range(0, 40) if (lambda y0: __import__("functools").reduce(lambda y, _: F(y), range(6 * k + 2), y0) != y0)(M(6 * k))]
    print("M(6k) fails to return after 6k+2 ticks for k in 0..39:", ret)
    ones = {M(6 * k) for k in range(0, 400)}
    miss = []
    for x in range(1 << 15):
        y = x; seen = set(); hit = y in ones
        while y not in seen and not hit:
            seen.add(y); y = F(y); hit = y in ones
        if not hit: miss.append(x)
    print("seeds below 2^15 whose orbit never meets some M(6k): %d %s" % (len(miss), miss[:8]))


if __name__ == "__main__":
    six_tick()
