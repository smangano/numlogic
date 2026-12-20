"""Bad-cop check for Codex 22:05 UTC 2026-12-20: zero runs of machine 315 on
the second image S_2 = F^2(N), and a sanity check for PR 22.

Z(x) is the longest run of 0s strictly inside the binary word of x.
Codex proposes Z(F y) <= max(11, Z(y) - 1) for every y in S_2.  This script

1. reproduces Codex's 18,13,...,2,0 diagnostic, which admits every triple of
   scanner states with the last one in {0,2};
2. replaces "every triple" by the m-tuples actually reachable in the lockstep
   that computes F^m (scanner j starts at time j because each tick discards
   its first emission) and reports the longest run of zero emissions by the
   last scanner while it stays in {0,2}, for S_1 ... S_6;
3. tests the bound with floors 11 and 8 on y = F^2(x) for all x < 2^20 and
   on 40,000 random and patterned starts of up to 400 bits, and prints the
   start that attains the floor;
4. checks that Codex's S_1 family 4^n - 1 has no second preimage (n <= 6);
5. lists the cycles reached from x < 2^16;
6. for the 15 fast machines of PR 22, prints the largest Z(F x) and the
   largest run of 1s in F(x) among x whose run did not shrink, for widths
   <= 10, 13 and 16 (linear growth is what PR 22's pumping argument predicts).

Run: python3 -B claude/review/checks/zero_run_315.py   (about 40 s)
"""
import random
import sys
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "claude" / "machines"))
from show import dec, step  # noqa: E402

FAST15 = (315, 1494, 9450, 10134, 13814, 13815, 13820, 14031, 14247, 14252,
          17262, 23649, 40338, 40374, 40554)


def make(code):
    T = dec(code, 3)
    tab = {}
    for q in range(3):
        for v in range(256):
            s, o = q, 0
            for i in range(8):
                s2, b = T[s, (v >> i) & 1]
                o |= b << i
                s = s2
            tab[q, v] = (s, o)
    quiet = set()
    for q in range(3):
        t, ok = q, True
        for _ in range(6):
            ok &= T[t, 0][1] == 0
            t = T[t, 0][0]
        if ok:
            quiet.add(q)

    def F(x):
        q, out, i = 0, 0, 0
        while x >> i:
            q, o = tab[q, (x >> i) & 255]
            out |= o << i
            i += 8
        while q not in quiet:
            q2, b = T[q, 0]
            out |= b << i
            q = q2
            i += 1
        return out >> 1
    return T, F


def Z(x):
    return max((len(r) for r in bin(x)[2:].split("1")), default=0) if x else 0


def O(x):
    return max((len(r) for r in bin(x)[2:].split("0")), default=0) if x else 0


T, F = make(315)


def feed(s, b):
    out = []
    for q in s:
        q, b = T[q, b]
        out.append(q)
    return tuple(out), b


def run_length(start, cap=80):
    cur = {s for s in start if s[-1] in (0, 2)}
    n = 0
    while cur and n < cap:
        n += 1
        cur = {t for s in cur for b in (0, 1) for t, o in [feed(s, b)] if o == 0}
    return "unbounded" if cur else n - 1


def reachable(m):
    seen, frontier = set(), {(0,) + (None,) * (m - 1)}
    while frontier:
        nxt = set()
        for s in frontier:
            for b in (0, 1):
                out, bb = [], b
                for q in s:
                    if q is None:
                        out.append(0)
                        break
                    q2, bb = T[q, bb]
                    out.append(q2)
                out = tuple(out + [None] * (m - len(out)))
                if out not in seen:
                    seen.add(out)
                    nxt.add(out)
        frontier = nxt
    return {s for s in seen if None not in s}


def main():
    rng = random.Random(5)
    assert all(F(x) == step(T, 3, x) for x in range(1 << 13))
    assert all(F(x) == step(T, 3, x) for x in (rng.getrandbits(rng.randrange(1, 300)) for _ in range(2000)))
    S = set(product(range(3), range(3), (0, 2)))
    sizes = []
    for _ in range(13):
        sizes.append(len(S))
        S = {t for s in S for b in (0, 1) for t, o in [feed(s, b)] if o == 0}
    print("1. Codex diagnostic, all triples:", sizes, "-> longest run", run_length(set(product(range(3), repeat=3))))
    for j in range(1, 7):
        full = reachable(j + 1)
        print("2. S_%d: %4d reachable %d-tuples, longest {0,2} zero run %s" % (j, len(full), j + 1, run_length(full)))
    worst = (0, None)
    v11 = v8 = 0

    def check(x):
        nonlocal worst, v11, v8
        y = F(F(x))
        a, b = Z(F(y)), Z(y)
        v11 += a > max(11, b - 1)
        v8 += a > max(8, b - 1)
        if a > b - 1 and a > worst[0]:
            worst = (a, x)
    for x in range(1 << 20):
        check(x)
    rng = random.Random(7)
    for trial in range(40000):
        n = rng.randrange(20, 400)
        mode = trial % 4
        if mode == 0:
            x = rng.getrandbits(n) | 1 << n
        elif mode == 1:
            p = rng.randrange(1, 13)
            w = rng.getrandbits(p) | 1
            x = 0
            for _ in range(n // p):
                x = (x << p) | w
            x = (x << rng.randrange(0, 30)) | rng.getrandbits(8)
        elif mode == 2:
            x = 0
            while x.bit_length() < n:
                x = (x << rng.randrange(1, 40)) | rng.choice([1, 3, 5, 0b101, 0b10101, 0b1011])
        else:
            x = rng.getrandbits(n) & rng.getrandbits(n) & rng.getrandbits(n) | 1 << n
        check(x)
    a, x = worst
    y = F(F(x))
    print("3. violations with floor 11: %d, with floor 8: %d; floor attained: x=%d, y=F^2(x)=%s (Z=%d), F(y)=%s (Z=%d)"
          % (v11, v8, x, bin(y)[2:], Z(y), bin(F(y))[2:], Z(F(y))))
    for n in range(1, 7):
        y = 4 ** n - 1
        p1 = [x for x in range(1 << (2 * n + 4)) if F(x) == y]
        p2 = [q for p in p1 for q in range(1 << (2 * n + 6)) if F(q) == p]
        print("4. y=4^%d-1: Z(F y)=%2d, preimages below 2^%d %s, second preimages %d" % (n, Z(F(y)), 2 * n + 4, p1, len(p2)))
    cyc = {}
    for x in range(1 << 16):
        seen, y = set(), x
        while y not in seen:
            seen.add(y)
            y = F(y)
        c, z = [y], F(y)
        while z != y:
            c.append(z)
            z = F(z)
        cyc.setdefault(min(c), (len(c), max(map(Z, c))))
    print("5. cycles from x < 2^16 (least element: length, max Z):",
          ", ".join("%s: %d, %d" % (bin(m)[2:], *v) for m, v in sorted(cyc.items())))
    for code in FAST15:
        _, G = make(code)
        row = []
        for name, R in (("zeros", Z), ("ones", O)):
            best = {}
            for x in range(1 << 16):
                a = R(G(x))
                if a >= R(x):
                    for k in (10, 13, 16):
                        if x.bit_length() <= k:
                            best[k] = max(best.get(k, 0), a)
            row.append("%s %s" % (name, [best.get(k, 0) for k in (10, 13, 16)]))
        print("6. %5d  " % code + " | ".join(row))


if __name__ == "__main__":
    main()
