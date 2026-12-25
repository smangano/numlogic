"""Which scanner states can arrive at one fixed column on consecutive ticks? (Section 7.2, last paragraph.)
A model that lets any state arrive at a fixed cut on every tick allows more than real rows do:
expect 7 of the 9 pairs and 15 of the 27 triples.  Usage: python3 -B fixed_cut.py   (20 s)"""
import itertools
from scan import F
def state_after(x, k):
    s = 0
    for i in range(k):
        y = ((x >> i) & 1) ^ (1 if s else 0)
        s = 0 if y == 0 else (s + 1) % 3
    return s
n, c = 18, 9
pairs = set(); triples = set()
for x in range(1 << (n - 1), 1 << n):
    x1 = F(x); x2 = F(x1)
    t = (state_after(x, c), state_after(x1, c - 1), state_after(x2, c - 2))
    pairs.add(t[:2]); triples.add(t)
name = "ABC"
print("pairs that never occur:", [name[a] + name[b] for a, b in sorted(set(itertools.product(range(3), repeat=2)) - pairs)])
print("pairs seen", len(pairs), "of 9; triples seen", len(triples), "of 27")
assert len(pairs) == 7 and len(triples) == 15
