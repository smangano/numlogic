"""Independent check of PR 77's transient comparison (bad-cop thread, 25 December 2026).

    python3 -B claude/review/checks/transient_review.py PATH/TO/results/transients

Standard library only, a few seconds.  Shares no code with experiments/TransientComparison.py.  Recomputes 1494 and
shortcut Collatz on the frozen seeds: variance ratios at 2 and 16 ticks for bit length and interpolated size, checked
against observations.csv; then autocorrelations of the steps, the ratio at longer lags, and both
ratios on fresh wide inputs from tick 0.  1494 is run from its
arithmetic table, entry code // 6**(2q+b) % 6 = 2*next + out, with the first output dropped.
"""
import csv
import random
import sys
from fractions import Fraction as Fr
from statistics import median


def scanner(code):
    T = [divmod(code // 6 ** j % 6, 2) for j in range(6)]
    # eight input bits at a time
    block = []
    for q in range(3):
        row = []
        for v in range(256):
            s, o = q, 0
            for i in range(8):
                s, e = T[2 * s + (v >> i & 1)]
                o |= e << i
            row.append((s, o))
        block.append(row)

    def tick(x):
        s, out = 0, bytearray()
        for v in x.to_bytes(x.bit_length() // 8 + 2, "little"):
            s, o = block[s][v]
            out.append(o)
        assert T[2 * s] == (s, 0), "not quiet at the end"
        return int.from_bytes(out, "little") >> 1
    return tick


def collatz(x):
    return (3 * x + 1) // 2 if x & 1 else x // 2


def size(x, smooth):
    if x == 0:
        return Fr(0)
    k = x.bit_length() - 1
    return Fr(x, 1 << k) + k if smooth else Fr(k + 1)


def ratio(g, q):
    L = len(g) - 1
    m = (g[-1] - g[0]) / L
    s2 = sum((g[i + 1] - g[i] - m) ** 2 for i in range(L)) / (L - 1)
    if not s2:
        return None
    return sum((g[i + q] - g[i] - q * m) ** 2 for i in range(L - q + 1)) / ((L - q + 1) * q * (1 - Fr(q, L)) * s2)


def fratio(g, q):
    L = len(g) - 1
    m = (g[-1] - g[0]) / L
    s2 = sum((g[i + 1] - g[i] - m) ** 2 for i in range(L)) / (L - 1)
    return sum((g[i + q] - g[i] - q * m) ** 2 for i in range(L - q + 1)) / ((L - q + 1) * q * (1 - q / L) * s2)


def autocorr(g, k):
    d = [b - a for a, b in zip(g, g[1:])]
    m = sum(d) / len(d)
    d = [v - m for v in d]
    return sum(a * b for a, b in zip(d, d[k:])) / sum(a * a for a in d)


def main(folder):
    seeds = {(int(r["n"]), int(r["i"])): int(r["seed_hex"], 16) for r in csv.DictReader(open(folder + "/seeds.csv"))}
    theirs = {(r["machine"], int(r["n"]), int(r["i"])): r for r in csv.DictReader(open(folder + "/observations.csv"))}
    names = {"3x+1": collatz, "1494": scanner(1494)}
    V = {}
    for name, f in names.items():
        for n in (512, 1024):
            paths = []
            for i in range(32):
                x = seeds[n, i]
                assert x.bit_length() == n
                for _ in range(n):
                    x = f(x)
                w, u = [size(x, 0)], [size(x, 1)]
                for _ in range(1024):
                    x = f(x)
                    w.append(size(x, 0))
                    u.append(size(x, 1))
                row = theirs[name, n, i]
                uf = [float(v) for v in u]
                for key, val in (("w2", float(ratio(w, 2))), ("w16", float(ratio(w, 16))),
                                 ("u2", fratio(uf, 2)), ("u16", fratio(uf, 16))):
                    assert abs(val - float(row[key])) < 1e-9 * max(1, val), (name, n, i, key, val, row[key])
                    V[name, n, i, key] = val
                paths.append(([float(v) for v in w], uf))
            print(f"{name}, n = {n}: 32 windows, all four ratios equal observations.csv")
            for label, j in (("bit length  ", 0), ("interpolated", 1)):
                ac = " ".join(f"{median(autocorr(p[j], k) for p in paths):+.2f}" for k in (1, 2, 3, 4, 5, 6, 8, 12))
                vr = " ".join(f"{median(fratio(p[j], q) for p in paths):.2f}" for q in (2, 4, 8, 16, 32, 64))
                print(f"   {label} median autocorrelation at lags 1-6, 8, 12: {ac};  ratio at 2, 4, 8, 16, 32, 64: {vr}")
    # no anchor and no frozen seeds: ticks 0..1024 of 32 other inputs of 6000 random bits
    rng = random.Random(7)
    fresh = [rng.getrandbits(6000) | 1 << 5999 for _ in range(32)]
    for name, f in names.items():
        ws, us = [], []
        for x in fresh:
            w, u = [], []
            for t in range(1025):
                w.append(float(size(x, 0)))
                u.append(float(size(x, 1)))
                x = f(x)
            ws.append(w)
            us.append(u)
        print(f"{name}, 32 fresh 6000-bit inputs from tick 0: median ratio at 2 and 16, bit length "
              f"{median(fratio(g, 2) for g in ws):.2f} {median(fratio(g, 16) for g in ws):.2f}, interpolated "
              f"{median(fratio(g, 2) for g in us):.2f} {median(fratio(g, 16) for g in us):.2f}")
    for key in ("w2", "w16", "u2", "u16"):
        print(key, "1494 lower on", *(sum(V["1494", n, i, key] < V["3x+1", n, i, key] for i in range(32)) for n in (512, 1024)),
              "of 32; ranges", *(f"{m} {min(V[m, n, i, key] for n in (512, 1024) for i in range(32)):.2f}.."
                                 f"{max(V[m, n, i, key] for n in (512, 1024) for i in range(32)):.2f}" for m in names))


if __name__ == "__main__":
    main(sys.argv[1])
