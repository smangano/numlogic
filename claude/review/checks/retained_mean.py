"""On a scanner that keeps every input bit, a price cannot fall in the bulk.

Bad-cop review, 24 December 2026.  Run from the repository root (20 seconds):

    python3 -B claude/review/checks/retained_mean.py

Setting.  A reader price is P(x) = sum over the cells of x, low cell first up to the top one, of
w(reader state, cell) + e(reader state after the top cell), for a deterministic finite reader, with
|w| <= W and |e| <= W.  F is one tick of the scanner.

Statement (proof on the board, same date; this file only tests it).  Let every state of the scanner emit both
output bits (the seven codes of SmallMachineMethodAudit.retainedCodes), and let c be the longest flush.  Then
for EVERY reader and EVERY weights, price or not, and every n,

    | mean over x < 2^(n+1) of  P(x) - P(F(x)) |  <=  (c + 5) * W.

Reason in one line: F(b + 2y) is the scan of y from the state reached on b, and on n cells that scan is a
bijection, so the outputs are the inputs in another order, up to the cells at the two ends.

Consequence.  If P is a price, P(x) - P(F(x)) >= 0 always, so it is a non-negative number with a mean that is
bounded for all widths.  Part 2 shows that the two prices proved for 13815 and 40374, machines that lose bits,
do the opposite: their mean fall grows with the width.

Part 1  the bound, on the seven bit-keeping codes, for random readers with random weights (not prices).
Part 1b the same random readers on four codes that lose bits: the mean is not bounded there.
Part 2  the two proved prices: mean fall in one tick by input width.
"""
import json
import random
import sys

import numpy as np

sys.path.insert(0, "claude/machines")
from show import dec, step      # noqa: E402

KEEP = [1494, 14031, 1611, 11286, 20358, 23643, 28724]
LOSE = [13815, 40374, 14247, 13814]
N = 15          # all x below 2^N
W = 8
READERS = 6
STATES = 6


def flush_length(T):
    c = 0
    for q in range(3):
        s, k = q, 0
        while T[(s, 0)] != (s, 0):
            s = T[(s, 0)][0]
            k += 1
            assert k < 10
        c = max(c, k)
    return c


def price_all(dfa, w, e, top):
    """P(x) for every x below 2^top, vectorised over x."""
    x = np.arange(1 << top, dtype=np.int64)
    r = np.zeros(x.shape, dtype=np.int64)
    tot = np.zeros(x.shape, dtype=np.int64)
    for i in range(top):
        rest = x >> i
        inside = rest != 0
        idx = 2 * r + (rest & 1)
        tot += np.where(inside, w[idx], 0)
        r = np.where(inside, dfa[idx], r)
    return tot + e[r]


def price_of(dfa, w, e, values):
    out = np.empty(len(values), dtype=np.int64)
    for k, v in enumerate(values):
        r, tot = 0, 0
        while v:
            idx = 2 * r + (v & 1)
            tot += int(w[idx])
            r = int(dfa[idx])
            v >>= 1
        out[k] = tot + int(e[r])
    return out


def means(code, rng):
    T = dec(code, 3)
    Fx = [step(T, 3, x) for x in range(1 << N)]
    rows = []
    for _ in range(READERS):
        dfa = np.array([rng.randrange(STATES) for _ in range(2 * STATES)], dtype=np.int64)
        w = np.array([rng.randint(-W, W) for _ in range(2 * STATES)], dtype=np.int64)
        e = np.array([rng.randint(-W, W) for _ in range(STATES)], dtype=np.int64)
        d = price_all(dfa, w, e, N) - price_of(dfa, w, e, Fx)
        csum = np.cumsum(d)
        rows.append([float(csum[(1 << n) - 1]) / (1 << n) for n in range(6, N + 1)])
    return T, np.array(rows)


def part1():
    rng = random.Random(20261224)
    print(f"Part 1. Mean of P(x) - P(F(x)) over all x below 2^n; {READERS} random readers with {STATES} states, weights in [-{W}, {W}].")
    print(f"        Columns: largest |mean| over the readers for n = 6 to 10, and for n = 11 to {N}.")
    for code in KEEP:
        T, m = means(code, rng)
        assert all(T[(q, 0)][1] != T[(q, 1)][1] for q in range(3)), code
        c = flush_length(T)
        early, late = float(np.abs(m[:, :5]).max()), float(np.abs(m[:, 5:]).max())
        print(f"   {code:5d} keeps bits, flush {c}: {early:6.2f}  {late:6.2f}   bound (c + 5) W = {(c + 5) * W}")
        assert max(early, late) <= (c + 5) * W
        assert late <= early + 0.5          # no growth with n (an oscillating mean is allowed, a growing one is not)
    print("Part 1b. The same kind of reader on machines that lose bits: the mean grows with n.")
    grew = 0
    for code in LOSE:
        T, m = means(code, rng)
        assert any(T[(q, 0)][1] == T[(q, 1)][1] for q in range(3)), code
        early, late = float(np.abs(m[:, :5]).max()), float(np.abs(m[:, 5:]).max())
        k = int(np.abs(m[:, -1]).argmax())
        print(f"   {code:5d} loses bits: {early:6.2f}  {late:6.2f}   one reader at n = 7, 9, 11, 13, 15: "
              + ", ".join(f"{m[k, j]:+.2f}" for j in (1, 3, 5, 7, 9)))
        grew += late > early + 1.0
    assert grew == len(LOSE)


def part2():
    print("Part 2. The two proved prices (ghost-colours/wdfa_*.json): mean fall in one tick over all inputs of exactly the given width.")
    for name in ("wdfa_13815.json", "wdfa_40374.json"):
        w = json.load(open("claude/review/checks/ghost-colours/" + name))
        n = w["n"]
        dfa = np.array(w["dfa"], dtype=np.int64)
        price = np.array(w["sol"][:2 * n], dtype=np.int64)
        end = np.array(w["sol"][2 * n:], dtype=np.int64)
        T = dec(w["code"], 3)
        top = 18
        Fx = [step(T, 3, x) for x in range(1 << top)]
        d = price_all(dfa, price, end, top) - price_of(dfa, price, end, Fx)
        assert d.min() >= 0
        out = []
        for k in range(6, top + 1, 2):
            out.append(float(d[1 << (k - 1): 1 << k].mean()))
        print(f"   {w['code']} ({n} states, cell prices {int(price.min())} to {int(price.max())}): widths 6, 8, ..., {top}: "
              + ", ".join(f"{v:.2f}" for v in out))
        steps = [b - a for a, b in zip(out, out[1:])]
        assert min(steps) > 0.4, steps
        print(f"      rise per extra cell, last four steps: {sum(steps[-4:]) / 8:.3f}")


if __name__ == "__main__":
    part1()
    part2()
    print("all assertions passed")
