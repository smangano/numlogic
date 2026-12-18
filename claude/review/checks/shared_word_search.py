"""Checks for Codex's dimension-free lattice test (notes/lattice-coordinate-covers.md,
board 2026-12-18 13:25 to 13:35 UTC).

Part 1  Codex's numerics: the bound 867 and the forbidden balanced prefix.
Part 2  Does the proposed search over shared A/E decisions terminate?  With all
        labels 1..m, the word "always A" keeps label m, never discards anything,
        satisfies 65 a >= 41 t, and stays feasible as long as some label is odd
        at every tick.  This checks that for m = 867 and 5,000 ticks.
Part 3  Size of the search tree: number of feasible prefixes by depth for a
        few maxima m, branching on A or E with Codex's rules (E needs every kept
        label even and m kept; every recorded odd set needs a kept witness;
        65 a >= 41 t on every prefix).
Imports nothing from the repository.
"""


def part1():
    D = 2**65 - 3**41
    S = sum(2**(65 * i // 41) * 3**(40 - i) for i in range(41))
    print("part 1: 867 D < S < 868 D:", 867 * D < S < 868 * D)
    A = {65 * i // 41 for i in range(41)}
    values = {x: x for x in range(1, 868)}
    for t in range(25):
        if t in A:
            values = {x: (3 * y + (y & 1)) // 2 for x, y in values.items()}
        else:
            values = {x: y // 2 for x, y in values.items() if y % 2 == 0}
        if t == 21:
            print("part 1: survivors after 22 ticks:", values)
    print("part 1: survivors after 25 ticks of the balanced word:", values)


def part2(m=867, T=5000):
    vals = list(range(1, m + 1))
    for t in range(T):
        if not any(v & 1 for v in vals):
            print("part 2: all labels even at tick", t)
            return
        vals = [(3 * v + (v & 1)) // 2 for v in vals]
    print("part 2: the all-A word with labels 1..%d is feasible for %d ticks (65a - 41t = %d)" % (m, T, 24 * T))


def part3(ms=(867, 601, 255), depth=40, cap=300000):
    for m in ms:
        frontier = [(tuple(range(1, m + 1)), tuple(range(1, m + 1)), (), 0)]  # labels, values, witness sets, a
        sizes = []
        for t in range(depth):
            new = []
            for labels, vals, wits, a in frontier:
                odd = frozenset(l for l, v in zip(labels, vals) if v & 1)
                # A
                if odd or True:
                    nv = tuple((3 * v + (v & 1)) // 2 for v in vals)
                    nw = wits + (odd,) if odd else None
                    if nw is not None:
                        new.append((labels, nv, nw, a + 1))
                # E
                if 65 * a >= 41 * (t + 1):
                    keep = [(l, v // 2) for l, v in zip(labels, vals) if v % 2 == 0]
                    kl = tuple(l for l, _ in keep)
                    if m in kl:
                        ks = set(kl)
                        if all(w & ks for w in wits):
                            new.append((kl, tuple(v for _, v in keep), wits, a))
            frontier = new
            sizes.append(len(frontier))
            if len(frontier) > cap:
                break
        print("part 3: m = %d, feasible prefixes by depth: %s" % (m, sizes))


if __name__ == "__main__":
    part1()
    part2()
    part3()
