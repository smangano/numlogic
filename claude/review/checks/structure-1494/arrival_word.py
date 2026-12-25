"""Can the top of a row of table 1494 follow a given word of width moves, whatever lies below?

    python3 -B claude/review/checks/structure-1494/arrival_word.py        about 45 s; add a number for longer chains (2 needs over 15 GB)

Same model as glider_adversary.py: only the top `keep` bits of the first row are known, and at every tick the scan
enters the lowest kept column in an arbitrary state.  G is +1 bit after the drop (+2 for the scan), S is -2 (-1 for the
scan).  Moves are followed for one word without restarting, so an empty layer excludes the word on every row that is
wide enough (width at least the number of ticks plus `keep`).  A surviving layer proves nothing.
"""
import itertools
import random
import sys
import time
from fractions import Fraction
from functools import lru_cache

from scan import F

CAP = 100000


@lru_cache(maxsize=None)
def scan_from(bits, q):
    out = []
    for b in bits:
        if q == 0:
            o, q = b, 1 if b else 0
        else:
            o = b ^ 1
            q = 2 if q == 1 and o else 0
        out.append(o)
    while q:
        out.append(1)
        q = 2 if q == 1 else 0
    while out and not out[-1]:
        out.pop()
    return tuple(out)


def tick(cur, move):
    """One tick.  A row whose top falls just below the kept columns is replaced by its bare top bit: that keeps every
    real continuation, because nothing but the position of the top was still known."""
    d = 2 if move == "G" else -1
    return {o or (1,) for c in cur for q in (0, 1, 2) for o in (scan_from(c, q),) if len(o) == len(c) + d}


def advance(cur, word):
    for move in word:
        cur = tick(cur, move)
    return cur


def follow(word, keep=1):
    cur = {low + (1,) for low in itertools.product((0, 1), repeat=keep - 1)}
    peak = 0
    for t, move in enumerate(word):
        cur = tick(cur, move)
        peak = max(peak, len(cur))
        if not cur:
            return t, peak, "excluded"
        if len(cur) > CAP:
            return t, peak, "cap"
    return len(word), peak, "survives"


def blocks(cur):
    """All blocks S G^(a-1) (SGGG)^r, a = 1, 2, 3, that can follow the configurations in cur."""
    for a in (1, 2, 3):
        now, r = advance(cur, "S" + "G" * (a - 1)), 0
        while now:
            yield (a, r), now
            now, r = advance(now, "SGGG"), r + 1


def fastest(chains):
    """Largest mean gain on a cycle of the graph whose edges are the allowed chains (overlapping in all but one block)."""
    edges = [(c[:-1], c[1:], c[-1][1] + c[-1][0] - 3, 4 * c[-1][1] + c[-1][0]) for c in chains]
    nodes = {v for e in edges for v in e[:2]}
    best = Fraction(-2)
    while True:     # raise the bound until no cycle beats it (Bellman-Ford with exact integers)
        num, den = best.numerator, best.denominator
        dist, back, hit = dict.fromkeys(nodes, 0), {}, None
        for _ in range(len(nodes) + 1):
            hit = None
            for e in edges:
                w = e[2] * den - e[3] * num
                if dist[e[0]] + w > dist[e[1]]:
                    dist[e[1]], back[e[1]], hit = dist[e[0]] + w, e, e[1]
            if hit is None:
                return best, cycle
        for _ in nodes:
            hit = back[hit][0]
        cycle, v = [], hit
        while not cycle or v != hit:
            cycle.append(back[v])
            v = back[v][0]
        best = Fraction(sum(e[2] for e in cycle), sum(e[3] for e in cycle))
        cycle = [e[1][-1] for e in reversed(cycle)]


def C(j):
    return "SGG" + "SGGG" * j


if __name__ == "__main__":
    for phase in range(4):      # control: glider_adversary.py reports 45, 44, 47, 46 for its phases
        print("control, periodic word", ("GGSG" * 2)[phase:phase + 4], *follow((("GGSG" * 40)[phase:])[:100]))
    for j in range(1, 11):
        t0 = time.time()
        one, two = follow("GGG" + C(j)), follow("GGG" + C(j) + C(j))
        print(f"C{j}: GGG C{j} (length {3 + len(C(j))}) {one};  GGG C{j} C{j} (length {3 + 2 * len(C(j))}) {two};  "
              f"speed {j}/{4 * j + 3};  {time.time() - t0:.1f} s", flush=True)
    for a, b in ((9, 10), (10, 9)):
        print(f"GGG C{a} C{b}:", follow("GGG" + C(a) + C(b)))
    # every word without GGGG is a chain of such blocks (a block with a = 4 would be another SGGG)
    t0 = time.time()
    chains = [((b,), now) for b, now in blocks({(1,)})]
    print(f"{len(chains)} blocks, longest r for a = 1, 2, 3: {[max(c[0][1] for c, _ in chains if c[0][0] == a) for a in (1, 2, 3)]}")
    for depth in range(2, 2 + (int(sys.argv[1]) if len(sys.argv) > 1 else 1)):
        chains = [(c + (b,), now) for c, old in chains for b, now in blocks(old)]
        speed, cycle = fastest([c for c, _ in chains])
        print(f"chains of {depth} blocks: {len(chains)}; fastest cycle {speed} = {float(speed):.5f}, blocks (a, r) {cycle};  "
              f"{time.time() - t0:.0f} s", flush=True)
        if depth == 2:      # real orbits of wide rows must only use allowed pairs
            allowed, seen, rng = {c for c, _ in chains}, set(), random.Random(3)
            for _ in range(60):
                x, moves = rng.getrandbits(1500) | 1 << 1499, ""
                for _ in range(1000):
                    y = F(x)
                    moves, x = moves + ("G" if y.bit_length() > x.bit_length() else "S"), y
                gaps = [len(g) + 1 for g in moves.split("S")[1:-1]]
                row = []
                for g in gaps:
                    if g < 4:
                        row.append((g, 0))
                    elif row:
                        row[-1] = (row[-1][0], row[-1][1] + 1)
                seen |= set(zip(row, row[1:]))
            assert seen <= allowed, seen - allowed
            print(f"60 random orbits of 1500-bit rows use {len(seen)} pairs, all allowed")
