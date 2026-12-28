"""Second check of the 11286 frequency data. No scanner tables from the first.

Here each masked layer tests R(R(x)) == x directly. Reconstruct accepted
integers from the terminal state, and use a literal suffix register to
verify the bound on intervals that avoid all masks.
"""
from collections import defaultdict
from pathlib import Path
import re

from SmallMachine11286Frequency import preimages  # for comparison only

ROOT = Path(__file__).resolve().parents[1]
NEXT = ((0, 1), (0, 2), (1, 0))


def raw(x):
    state = result = 0
    for i in range(x.bit_length()+3):
        bit = (x >> i) & 1
        result |= (bit ^ (state == 2)) << i
        state = NEXT[state][bit]
    assert state == 0
    return result


def cost(x):
    return 2 if raw(raw(x)) == x else -3


def tick(x):
    y = raw(x)
    return y ^ (y >> 1)


def inverse(x):
    word = 0
    while x:
        word ^= x
        x >>= 1
    result = word
    i = 0
    while word:
        if word & 3 == 3:
            result ^= 1 << (i+2)
            word >>= 2
            i += 2
        else:
            word >>= 1
            i += 1
    return result


def edge(layers, bit, mask):
    nxt = []
    for j, (q, r) in enumerate(layers):
        u = bit ^ (q == 2)
        v = u ^ (r == 2)
        if mask[j] == '1' and v != bit:
            return None
        nxt.append((NEXT[q][bit], NEXT[r][u] if mask[j] == '1' else 0))
        # Before reading this bit the previous R output is [q != A].
        bit = u ^ (q != 0)
    if len(layers) < len(mask):
        nxt.append((0, 0))
    return tuple(nxt)


def find(mask):
    start = ((0, 0),)
    sink = start * len(mask)
    back = defaultdict(list)
    seen = {start}
    pending = [start]
    while pending:
        q = pending.pop()
        for bit in (1, 0):
            v = edge(q, bit, mask)
            if v is None:
                continue
            if bit or q != sink:  # omit only the terminal zero self-loop
                back[v].append((bit, q))
            if v not in seen:
                pending.append(v)
                seen.add(v)
    pending = [(sink, 0, 0)]
    marked = set()
    while pending:
        q, x, depth = pending.pop()
        assert depth < len(seen), "Cycle on a path to the terminal state"
        if q == start:
            marked.add(x)
        for bit, v in back[q]:
            pending.append((v, x*2 + bit, depth+1))
    return marked


def avoidance(masks):
    k = max(map(len, masks)) - 1
    forbidden = [int(m, 2) for m in masks]
    ok = [all(a & x != a for a in forbidden) for x in range(2 << k)]
    h = [0] * (1 << k)
    for _ in range(len(h)):
        g = h.copy()
        for x, legal in enumerate(ok):
            if legal:
                q = x % len(h)
                g[q] = max(g[q], h[x//2] + (2 if x & 1 else -3))
        if g == h:
            assert max(h) == 14
            return
        h = g
    raise AssertionError("No upper bound found")


def excluded():
    source = (ROOT / "lean/SmallMachine11286Frequency.lean").read_text()
    block = source.split("def excluded : List Nat :=")[1].split(']')[0]
    exc = set(map(int, re.findall('[0-9]+', block)))
    remaining = exc.copy()
    cycles = []
    while remaining:
        z = start = min(remaining)
        charges = []
        while z in remaining:
            remaining.remove(z)
            charges.append(cost(z))
            z = tick(z)
        assert z == start and sum(charges) > 0
        cycles.append((start, len(charges), charges.count(-3)))
    assert len(exc) == 32 and len(cycles) == 6
    print("excluded cycles (minimum, length, active)", cycles)
    return exc


def main():
    masks = (ROOT / "results/11286/quiet-masks.txt").read_text().split()
    assert len(masks) == 154
    avoidance(masks)
    marked = set()
    for w in masks:
        seeds = find(w)
        assert seeds == preimages(w)[0], w
        marked.update(seeds)
    assert len(marked) == 943 and max(marked) == 4055229257969207348
    stats = []
    for seed in marked - excluded():
        score = {}
        for direction in (-1, 1):
            acc = peak = 0
            x = seed
            for t in range(1, 201):
                if direction == -1:
                    y = inverse(x)
                    assert tick(y) == x
                    x = y
                acc += cost(x)
                if direction == 1:
                    x = tick(x)
                peak = max(acc, peak)
                if acc <= -40:
                    break
            assert acc <= -40
            score[direction] = (peak, t)
        stats.append((score[1][0]+score[-1][0], score[1][1], score[-1][1]))
    assert len(stats) == 916 and list(map(max, zip(*stats))) == [40, 120, 102]
    x, charge = 449, 0
    for _ in range(60):
        charge += cost(x)
        x = tick(x)
    assert charge == 40
    print("All mask sets, interval bounds and the sharpness example agree.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so all checks are enabled.")
    main()
