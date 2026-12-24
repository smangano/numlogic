"""Three words defeat every local clipped score on 13815 and 40374, for every memory tested.

Run from the repository root:  python3 -B claude/review/checks/pair_three_words.py

Format under test (PR 66): a rank R = max(0, S) with R(x) <= width(x), R(Fx) <= max(0, R(x) - 1) and
R(x) = 0 only if x enters a cycle within c ticks (c = 3 on 13815, 4 on 40374).  S is a sum of charges read low
bit first, one charge per (scanner state, last m (state, bit) pairs, next bit) and one for the ending.

Consequences of validity:  mu(x) - c <= R(x), and R(F^k s) <= max(0, width(s) - k) for every seed s.

The argument.  For a run of ones long enough to fill the memory, the charge multisets of the three words
w(j), w(j+2), w(j+4) are in arithmetic progression, so S(w(j+2)) = (S(w(j)) + S(w(j+4))) / 2.
  13815: w(j) = 0 0 1^j.  For j = 3 mod 4, w(j) is tick j-2 of the seed 2^j + 1 (width j+1), so R(w(j)) <= 3.
         For j = 1 mod 4, w(j) enters a cycle at tick 7, so R(w(j)) >= 4.  Contradiction at the sharp deadline.
  40374: w(j) = 1^j 0 1.  For j = 0 mod 4 some seed of width j+3 reaches w(j) at tick j+3, so R(w(j)) = 0.
         For j = 2 mod 4, w(j) enters a cycle at tick 10, so R(w(j)) >= 6.  Contradiction even with up to
         5 extra ticks of deadline (or allowance in R <= width + a).
Everything below is a finite check of those facts; nothing here proves either deadline.
"""
import sys
from collections import Counter
sys.path.insert(0, "claude/machines")
from show import dec, step

def entry(F, x):
    seen = {}; i = 0
    while x not in seen:
        seen[x] = i; x = F(x); i += 1
    return seen[x]

def charges(T, memory, x):
    q, hist, keys = 0, (), []
    for i in range(x.bit_length()):
        b = (x >> i) & 1
        keys.append((q, hist, b)); hist = (hist + ((q, b),))[-memory:]; q = T[(q, b)][0]
    keys.append((q, hist, None))
    return Counter(keys)

def progression(T, memory, xs):
    a, b, c = (charges(T, memory, x) for x in xs)
    d = Counter(b); d.update(b); d.subtract(a); d.subtract(c)
    return not any(d.values())

word = lambda s: int(s[::-1], 2)                   # low-first text to integer

# ---- the wall identity: two zeros reset the scanner to C, so the part above evolves on its own
T = dec(13815, 3); F = lambda x: step(T, 3, x)
T2 = dec(40374, 3); G = lambda x: step(T2, 3, x)
A, B, C = 0, 1, 2
assert all(T[(T[(q, 0)][0], 0)][0] == C for q in range(3)) and T[(C, 0)] == (C, 0)
def raw_from_C(t):
    q, out, i = C, 0, 0
    while t:
        q, o = T[(q, t & 1)]; out |= o << i; t >>= 1; i += 1
    for _ in range(2):
        q, o = T[(q, 0)]; out |= o << i; i += 1
    return out
assert all(G(x) == raw_from_C(x) >> 1 for x in range(1, 1 << 12)), "40374 is the same scanner started in C"
cases = 0
for a in range(0, 11):
    for u in range(1 << a):
        for k in (2, 3, 5):
            for t in (1, 2, 3, 5, 6, 7, 11, 13, 0x5A5A5, 0xFFFFF1):
                x = u + (t << (a + k)); cases += 1
                assert F(x) == F(u) + (raw_from_C(t) << (a + k - 1))
                assert G(x) == G(u) + (raw_from_C(t) << (a + k - 1))
one = sum(F(u + (t << 9)) != F(u) + (raw_from_C(t) << 8) for u in range(1 << 8) for t in (1, 3, 5, 7))
assert one > 0
print(f"wall identity F(u + 2^(a+k) t) = F(u) + 2^(a+k-1) H(t) for k >= 2: {cases} cases on each machine, no failure; "
      f"with a single zero it fails in {one} of 1024 cases")
# closed form of the piece above a wall that starts as a single 1
low_first = lambda x: bin(x)[2:][::-1]
t = 1
for j in range(201):
    i, r = divmod(j, 4)
    assert low_first(t) == ("10" * (2 * i) + "1", "1" * (4 * i + 3), "10" * (2 * i) + "10111", "1" * (4 * i + 6))[r]
    t = raw_from_C(t)
print("H^j(1) for j = 0..200, low first: (10)^(2i) 1, 1^(4i+3), (10)^(2i) 10111, 1^(4i+6) for j = 4i, 4i+1, 4i+2, 4i+3")

# ---- 13815
J = 401
for j in range(7, J + 1):
    w = 4 * ((1 << j) - 1)
    if j % 4 == 3:
        x = (1 << j) + 1
        for _ in range(j - 2): x = F(x)
        assert x == w and entry(F, (1 << j) + 1) == j + 2
    if j % 4 == 1:
        assert entry(F, w) == 7
top = 0
for memory in range(1, J - 5):
    j = memory + (3 - memory) % 4                  # least j >= memory with j = 3 mod 4
    if j + 4 > J - 1: break
    assert progression(T, memory, [4 * ((1 << i) - 1) for i in (j, j + 2, j + 4)]), memory
    top = memory
print(f"13815: 0 0 1^j is tick j-2 of the seed 2^j + 1 for every j = 3 mod 4 up to {J - 2} (rank <= 3), and enters at tick 7 "
      f"for every j = 1 mod 4 up to {J} (rank >= 4); charge multisets in progression for every memory 1..{top}")
print(f"       so no clipped local score of memory 1..{top} is a rank for the deadline width + 3")
print(f"       side fact: the seed 2^j + 1 (width j+1 = 0 mod 4) enters at tick width + 1 for every such j up to {J - 2}")

# ---- 40374
seeds = {4: 76, 8: 1052, 12: 16386, 16: 262162, 20: 4194308, 24: 67108924, 28: 1073741838}
for j, s in seeds.items():
    assert s.bit_length() == j + 3
    x = s
    for _ in range(j + 3): x = G(x)
    assert x == word("1" * j + "01") and entry(G, s) == j + 7
for j in range(6, 400, 4): assert entry(G, word("1" * j + "01")) == 10
for j in range(8, 401, 4): assert entry(G, word("1" * j + "01")) == 4
top = 0
for memory in range(1, 25):
    j = memory + (-memory) % 4                     # least j >= memory with j = 0 mod 4
    if j < 4: j = 4
    if j + 4 > 28: break
    assert progression(T2, memory, [word("1" * i + "01") for i in (j, j + 2, j + 4)]), memory
    top = memory
print(f"40374: 1^j 0 1 is tick j+3 of a seed of width j+3 for j = 4, 8, ..., 28 (rank 0; those seeds enter at tick width + 4), "
      f"and enters at tick 10 for every j = 2 mod 4 up to 398 (rank >= 6 - extra ticks)")
print(f"       charge multisets in progression for every memory 1..{top}, so no clipped local score of memory 1..{top} "
      f"is a rank for any deadline from width + 4 to width + 9")
