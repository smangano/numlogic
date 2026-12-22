"""Direct enumeration of run-length translation laws in the M15 grammar
(board 2026-12-22 22:32 UTC), sample level only.

Words are two to four alternating runs, low bit first, ending in ones.
The two outside runs have lengths a and c; interior runs have length 1
or 2.  A law is: for all sampled (a, c) in a residue class mod 2 or 3 in
each coordinate, t ticks map the word to the same shape with lengths
(a + da, c + dc), da and dc constant and not both zero.

  python3 -B claude/review/checks/run_laws.py [codes...]
"""
import sys
from itertools import product
sys.path.insert(0, "claude/machines")
from show import dec, step

FAST = (1494, 13814, 13815, 14031, 14247, 40338, 40374)
GROW = (1611, 11286, 20358, 23643, 28724)


def word(first, runs):
    x, pos, bit = 0, 0, first
    for r in runs:
        if bit: x |= ((1 << r) - 1) << pos
        pos += r; bit ^= 1
    return x


def runs_of(x):
    """Low-first run lengths and the first bit; top run is ones."""
    if x == 0: return None, ()
    first, out, bit, n = x & 1, [], x & 1, 0
    while x:
        if (x & 1) == bit: n += 1
        else: out.append(n); bit ^= 1; n = 1
        x >>= 1
    out.append(n)
    return first, tuple(out)


def shapes():
    for k in (2, 3, 4):
        first = k % 2          # last run is ones
        for mid in product((1, 2), repeat=k - 2):
            yield first, mid


def laws(code, tmax=8, lo=9, hi=27):
    T = dec(code, 3)
    found = []
    for first, mid in shapes():
        img = {}
        for a in range(lo, hi):
            for c in range(lo, hi):
                x = word(first, (a,) + mid + (c,)); row = []
                for t in range(tmax):
                    x = step(T, 3, x); row.append(runs_of(x))
                img[a, c] = row
        for m in (1, 2, 3):
            for ra in range(m):
                for rc in range(m):
                    pts = [(a, c) for a in range(lo, hi) for c in range(lo, hi) if a % m == ra and c % m == rc]
                    for t in range(tmax):
                        ds = set()
                        for a, c in pts:
                            f, r = img[a, c][t]
                            if f != first or len(r) != len(mid) + 2 or r[1:-1] != mid: ds = None; break
                            ds.add((r[0] - a, r[-1] - c))
                            if len(ds) > 1: break
                        if ds and len(ds) == 1 and ds != {(0, 0)}:
                            found.append((first, mid, m, ra, rc, t + 1, ds.pop()))
    # keep the coarsest class and the least tick count for each (shape, shift direction)
    keep = []
    for f in sorted(found, key=lambda z: (z[2], z[5])):
        first, mid, m, ra, rc, t, d = f
        if any(g[0] == first and g[1] == mid and ra % g[2] == g[3] and rc % g[2] == g[4] and m % g[2] == 0
               and t % g[5] == 0 and d == tuple(v * (t // g[5]) for v in g[6]) for g in keep):
            continue
        keep.append(f)
    return keep


if __name__ == "__main__":
    for code in (tuple(map(int, sys.argv[1:])) or (13820,) + FAST + GROW):
        ls = laws(code)
        print(code, "laws:", len(ls), flush=True)
        for first, mid, m, ra, rc, t, d in ls:
            print("   starts with", first, "interior", mid, "| a =", ra, "mod", m, ", c =", rc, "mod", m,
                  "|", t, "ticks | shift", d)
