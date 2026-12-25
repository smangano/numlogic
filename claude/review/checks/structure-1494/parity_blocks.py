"""The two facts behind the bound on dropped-bit blocks (Section 7.4 of notes/1494-structure.md).

(1) The first L dropped bits of an input determine its low L bits: checked as a bijection on all inputs below 2^L.
(2) Hence two ticks of one orbit whose rows are at most L bits wide and whose next L dropped bits agree hold the
    same row.  Checked on real orbits: before a cycle is entered, the blocks at such ticks are pairwise distinct.
Usage: python3 -B parity_blocks.py   (15 s)"""
import random
from scan import F
L = 14
seen = set()
for x in range(1 << L):
    y = x; w = 0
    for i in range(L): w |= (y & 1) << i; y = F(y)
    seen.add(w)
assert len(seen) == 1 << L
print(f"(1) the first {L} dropped bits take {len(seen)} different values on the {1 << L} inputs below 2^{L}: a bijection")
rng = random.Random(3); orbits = 0; ticks = 0
for _ in range(200):
    n = rng.randrange(20, 60); x = rng.getrandbits(n) | (1 << (n - 1))
    orb = []; pos = {}
    while x not in pos: pos[x] = len(orb); orb.append(x); x = F(x)
    pre = pos[x]                              # ticks before the cycle is entered
    bits = [y & 1 for y in orb] + [y & 1 for y in orb[pre:]] * (2 + 2 * max(orb).bit_length() // max(1, len(orb) - pre))
    for Lb in (max(y.bit_length() for y in orb),):
        blocks = {}
        for t in range(pre):
            if orb[t].bit_length() <= Lb:
                b = tuple(bits[t:t + Lb]); assert b not in blocks, "two different rows with the same block"
                blocks[b] = t
        ticks += len(blocks)
    orbits += 1
print(f"(2) {orbits} random orbits, {ticks} ticks before their cycles: all blocks distinct")
