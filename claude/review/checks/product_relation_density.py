"""Does reading the interior change the rate at which pairs are missed?

Experiment proposed on the board (2026-12-18 01:13) with Codex's stratified
design (01:16).  Shortcut Collatz, d ticks, n = d + 64 bit seeds.

A pair (x, y = T^d x) is counted as missed by
  base : numerical order (both directions inside one width) + width residues mod L
         -> missed iff width(y) - width(x) is a positive multiple of L
  +A2  : base, plus the product relations "in the language, then outside it" for
         every complete DFA with 2 states reading low bit first
         -> missed iff additionally no such DFA ends in different states on x and y
  +A3  : the same with every DFA with at most 3 states.
A product relation from a k-state DFA is a valid well-founded transitive reader
with about 2k states; this is a necessary-condition test only, since other
interior readers exist.

Stratified by s = number of odd ticks among the first d: parity vectors with
exactly s ones are sampled uniformly and mapped to the residue of x mod 2^d by
the Terras bijection; strata are weighted by C(d, s) / 2^d.  Strata with s far
below d*log2/log3 contribute nothing (y < x) and are skipped.
Imports nothing from the repository.  Needs NumPy.
"""
import math, random
from itertools import product
import numpy as np


def automata(k):
    maps = list(product(range(k), repeat=k))
    d0 = np.array([m0 for m0 in maps for _ in maps], dtype=np.int64)
    d1 = np.array([m1 for _ in maps for m1 in maps], dtype=np.int64)
    return d0, d1                                    # shape (k^(2k), k)


def finals(word_bits, tabs):
    d0, d1 = tabs
    idx = np.arange(d0.shape[0])
    st = np.zeros(d0.shape[0], dtype=np.int64)
    for bit in word_bits:
        st = (d1 if bit else d0)[idx, st]
    return st


def low_first(v):
    return [int(c) for c in bin(v)[:1:-1]]


def seed_with_parities(par, rng, extra=64):
    d = len(par)
    r, v, p3 = 0, 0, 1
    for t, want in enumerate(par):
        if (v & 1) != want:
            r += 1 << t
            v += p3
        if v & 1:
            v = (3 * v + 1) >> 1
            p3 *= 3
        else:
            v >>= 1
    H = rng.getrandbits(extra - 1) | (1 << (extra - 1))
    return r + (H << d), v + p3 * H


def run(d, L, per, rng, A2, A3):
    p = math.log(2) / math.log(3)
    s0 = int(p * d) - 1
    tot = {"gt": 0.0, "base": 0.0, "A2": 0.0, "A3": 0.0}
    hits = {"base": 0, "A2": 0, "A3": 0}
    for s in range(s0, min(d, s0 + 28) + 1):
        w = math.comb(d, s) / 2 ** d
        c = {"gt": 0, "base": 0, "A2": 0, "A3": 0}
        for _ in range(per):
            ones = set(rng.sample(range(d), s))
            x, y = seed_with_parities([1 if i in ones else 0 for i in range(d)], rng)
            if y <= x:
                continue
            c["gt"] += 1
            g = y.bit_length() - x.bit_length()
            if g <= 0 or g % L:
                continue
            c["base"] += 1
            bx, by = low_first(x), low_first(y)
            if (finals(bx, A2) != finals(by, A2)).any():
                continue
            c["A2"] += 1
            if (finals(bx, A3) != finals(by, A3)).any():
                continue
            c["A3"] += 1
        for key in tot:
            tot[key] += w * c[key] / per
        for key in hits:
            hits[key] += c[key]
    return tot, hits


if __name__ == "__main__":
    rng = random.Random(20261218)
    A2, A3 = automata(2), automata(3)
    cst = 1 - (lambda q: -q * math.log2(q) - (1 - q) * math.log2(1 - q))(math.log(2) / math.log(3))
    print("L = 6; %d two-state and %d three-state automata; rate c = %.4f" % (A2[0].shape[0], A3[0].shape[0], cst))
    print("   d     y>x        base       +A2        +A3      | A2/base  A3/base | raw hits base/A2/A3")
    for d in (40, 60, 80, 100, 120):
        tot, hits = run(d, 6, 1500, rng, A2, A3)
        b = tot["base"]
        print(" %4d  %9.2e  %9.2e  %9.2e  %9.2e |  %6.4f   %6.4f | %d / %d / %d"
              % (d, tot["gt"], b, tot["A2"], tot["A3"], tot["A2"] / b if b else 0,
                 tot["A3"] / b if b else 0, hits["base"], hits["A2"], hits["A3"]))
