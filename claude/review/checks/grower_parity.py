"""Independent replay of the 11286 parity record in PR 42, a held-out
window for its two flagged statistics, and the width increments that
parity tests do not look at (board 2026-12-22 17:57 and 18:03 UTC).

Own scanner: 16-bit chunks, flush until the state is silent, checked
against show.step on the first 300 ticks."""
import sys, math
sys.path.insert(0, "claude/machines")
from show import dec, step


def make(code):
    T = dec(code, 3)
    look = []
    for q in range(3):
        row = []
        for c in range(1 << 16):
            s, v = q, 0
            for i in range(16):
                s, o = T[s, (c >> i) & 1]
                v |= o << i
            row.append((s, v))
        look.append(row)
    tail = []
    for q in range(3):
        s, v, i = q, 0, 0
        for i in range(16):
            s, o = T[s, 0]
            v |= o << i
        tail.append(v)

    def F(x):
        nb = ((x.bit_length() + 15) // 16) * 2
        xb = x.to_bytes(nb, "little")
        q, out = 0, bytearray()
        for k in range(0, nb, 2):
            q, v = look[q][xb[k] | xb[k + 1] << 8]
            out += v.to_bytes(2, "little")
        out += tail[q].to_bytes(2, "little")
        return int.from_bytes(out, "little") >> 1
    return T, F


def two_sided(k, n):
    z = abs(k - n / 2) / math.sqrt(n / 4)
    return math.erfc(z / math.sqrt(2))


def main(code, seed, ticks):
    T, F = make(code)
    x = seed
    par, wid = bytearray(), []
    for t in range(ticks):
        par.append(x & 1); wid.append(x.bit_length())
        y = F(x)
        if t < 300: assert y == step(T, 3, x), t
        x = y
    wid.append(x.bit_length())
    print(code, "seed", seed, "width at 100000:", wid[100000] if ticks >= 100000 else None, "at end:", wid[-1])
    def stats(a, b, name):
        s = par[a:b]; n = len(s)
        ones = sum(s); alt = sum(s[i] != s[i + 1] for i in range(n - 1))
        l116 = sum(s[i] != s[i + 116] for i in range(n - 116))
        print("%s ticks %d-%d: ones %d, runs %d, adjacent differ %.3f%% (p %.4f), lag 116 differ %.3f%% (p %.4f)"
              % (name, a, b - 1, ones, alt + 1, 100 * alt / (n - 1), two_sided(alt, n - 1),
                 100 * l116 / (n - 116), two_sided(l116, n - 116)))
    if ticks >= 99328: stats(5120, 99328, "PR 42 window")
    if ticks >= 194208 + 0: stats(100000, 194208, "held-out window")
    d = [wid[t + 1] - wid[t] for t in range(ticks)]
    from collections import Counter
    print("width change per tick:", sorted(Counter(d).items()))
    W = 10000
    print("drift per tick in windows of 10,000:", [round(sum(d[i:i + W]) / W, 4) for i in range(0, ticks - W + 1, W)])
    m = sum(d) / len(d); var = sum((v - m) ** 2 for v in d) / len(d)
    ac = [sum((d[i] - m) * (d[i + k] - m) for i in range(len(d) - k)) / (len(d) - k) / var for k in (1, 2, 3, 6)]
    print("mean %.4f, variance %.4f, autocorrelation at lags 1,2,3,6: %s" % (m, var, [round(v, 3) for v in ac]))
    pc = Counter((par[t], d[t]) for t in range(ticks))
    print("parity versus width change (parity, change): count ->", sorted(pc.items()))


if __name__ == "__main__":
    main(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]))
