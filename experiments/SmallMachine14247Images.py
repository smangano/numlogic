"""Exact finite deadline check for scanner 14247.

Run python3 -B experiments/SmallMachine14247Images.py. For each n from 1 to
32, track the image of [0, 2^n) through tick 2n+3. The cycle set is closed,
so the first tick whose image is contained in it is the worst entry time
on the whole interval. This does not prove a deadline for larger widths.
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "claude" / "machines"))
from show import dec, step


CYCLE = {0, 1, 15, 29, 58, 117, 30, 59}
TABLE = dec(14247, 3)


class Images:
    """Intern finite sets of natural numbers as low-bit-first binary tries.

    Node (L,R) denotes {2*x for x in L} union {2*x+1 for x in R}.
    The two branches are disjoint, even if L and R share an ID. IDs 0
    and 1 denote the empty set and {0}, respectively. Ending at {0}
    means all higher input bits are zero, so a raw scan still flushes.
    """

    def __init__(self):
        self.nodes = [(0, 0), (1, 0)]
        self.index = {pair: i for i, pair in enumerate(self.nodes)}
        self.count = [0, 1]
        self.unions = {}
        self.scans = {}

    def node(self, left, right):
        pair = left, right
        if pair not in self.index:
            self.index[pair] = len(self.nodes)
            self.nodes.append(pair)
            self.count.append(self.count[left] + self.count[right])
        return self.index[pair]

    def union(self, a, b):
        # Once the low bit is discarded the sets can overlap.
        if a == b or not b:
            return a
        if not a:
            return b
        key = (a, b) if a < b else (b, a)
        if key not in self.unions:
            l, r = self.nodes[a]
            u, v = self.nodes[b]
            self.unions[key] = self.node(self.union(l, u), self.union(r, v))
        return self.unions[key]

    def scan(self, q, s):
        if not s:
            return 0
        if s == 1:
            # States A, B, C flush to {3}, {1}, {0}.
            return (self.node(0, self.node(0, 1)), self.node(0, 1), 1)[q]
        key = q, s
        if key not in self.scans:
            l, r = self.nodes[s]
            if q == 0:
                out = self.node(self.scan(2, r), self.scan(1, l))
            elif q == 1:
                out = self.node(0, self.scan(2, self.union(l, r)))
            else:
                out = self.node(self.scan(2, l), self.scan(0, r))
            self.scans[key] = out
        return self.scans[key]

    def tick(self, s):
        return self.union(*self.nodes[self.scan(0, s)])

    def words(self, s):
        if s == 1:
            yield 0
        elif s:
            for bit, child in enumerate(self.nodes[s]):
                for x in self.words(child):
                    yield 2*x + bit


def verify(n):
    # Separate pools keep the memory footprint bounded by one width.
    g = Images()
    s = 1
    for _ in range(n):
        s = g.node(s, s)
    explicit = set(range(1 << n)) if n <= 14 else None
    first = None
    deadline = 2*n + 3
    for t in range(deadline + 1):
        if t:
            s = g.tick(s)
            if explicit is not None:
                explicit = {step(TABLE, 3, x) for x in explicit}
        count = g.count[s]
        if explicit is not None and (count != len(explicit) or set(g.words(s)) != explicit):
            raise ValueError(f"direct comparison failed at width {n}, tick {t}")
        if t == n:
            mid = count
        inside = count <= len(CYCLE) and set(g.words(s)) <= CYCLE
        if first is None and inside:
            first = t
        if first is not None and not inside:
            raise ValueError(f"left a known cycle at width {n}, tick {t}")
    if first is None:
        raise ValueError(f"deadline missed at width {n}, tick {deadline}")
    return mid, first


def main():
    if {step(TABLE, 3, x) for x in CYCLE} != CYCLE:
        raise ValueError("cycle set is not closed")
    g = Images()
    for q in range(3):
        r, low = TABLE[q, 0]
        last, high = TABLE[r, 0]
        if last != 2 or TABLE[last, 0] != (2, 0) or list(g.words(g.scan(q, 1))) != [low+2*high]:
            raise ValueError(f"incorrect flush from state {q}")
    # Both branches contain {0,1}, hence the union after deletion has size two.
    pair = g.node(1, 1)
    four = g.node(pair, pair)
    if g.count[four] != 4 or g.union(*g.nodes[four]) != pair:
        raise ValueError("branch counting or overlapping union failed")
    x = 22616
    for t in range(34):
        if (x in CYCLE) != (t == 33) or (t == 32 and x != 10) or (t == 33 and x != 29):
            raise ValueError(f"witness 22616 disagrees at tick {t}")
        x = step(TABLE, 3, x)
    print("22616 (15 bits) first enters at tick 33, via 10 -> 29")
    print("n  images_at_n  worst_entry  worst_minus_2n")
    for n in range(1, 33):
        mid, first = verify(n)
        print(f"{n:2} {mid:12} {first:12} {first-2*n:15}", flush=True)


if __name__ == "__main__":
    main()
