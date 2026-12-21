"""How long are Codex's charge chains on the 15 open fast machines? (board 2026-12-21 06:47 UTC)

Template under test: score = p0*zeros + p1*ones + R(q, b), nonincreasing on every tick,
q the scanner state after the shortest word, b a finite register. On one orbit, positions
with the same q, strictly larger width and no fewer of the dearer letter force strictly
decreasing charges, so the register needs at least as many values as the chain is long.
Codex used starts 1..64 and 16 ticks. This asks whether the bound keeps growing with
larger starts, which would exclude every finite register, not only one or two bits.

Run: python3 -B claude/review/checks/charge_chains.py
"""
import os, sys
from multiprocessing import Pool

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "..", "machines"))
from show import dec, step

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "..", "..", "experiments"))
from SmallMachineRunScreen import FAST


def chain(T, seed, ticks):
    """Smaller of the two longest chains (zeros dear, ones dear) on this orbit."""
    x = seed; pts = []; best = [0, 0]; seen = set()
    for t in range(ticks + 1):
        if not x or x in seen: break
        seen.add(x)
        w = x.bit_length(); o = bin(x).count("1"); q = 0; y = x
        while y: q = T[q, y & 1][0]; y >>= 1
        L = []
        for b, n in enumerate((w - o, o)):
            l = 1 + max((p[4 + b] for p in pts if p[0] == q and p[1] < w and p[2 + b] <= n), default=0)
            L.append(l)
            if l > best[b]: best[b] = l
        pts.append((q, w, w - o, o, L[0], L[1]))
        x = step(T, 3, x)
    return min(best)


def row(code):
    T = dec(code, 3)
    out = []
    for N in (6, 8, 10, 12):
        out.append(max(chain(T, s, 6 * N) for s in range(1, 1 << N)))
    return code, out


def main():
    print("code: longest forced chain over starts below 2^6, 2^8, 2^10, 2^12 (6N ticks)")
    with Pool() as pool:
        for code, out in pool.map(row, FAST):
            print("%6d: %s%s" % (code, out, "   still growing" if out[3] > out[1] else ""))


if __name__ == "__main__":
    main()
