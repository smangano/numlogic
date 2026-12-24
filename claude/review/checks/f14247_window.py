"""Machine 14247 with its deleted cell: every 21 ticks cost a word at least one cell.

Run from the repository root:  python3 -B claude/review/checks/f14247_window.py        (about 1 minute)
Needs numpy for parts 3 and 5.  Everything here is a finite computation.

The picture.  One tick F reads the word low cell first from state A, pads with zeros, and deletes the lowest
output cell.  Stack m scanners: scanner 1 reads the word, scanner j reads what scanner j-1 emits, skipping its
first cell.  So scanner j is active from column j-1 on, and cell i of F^m(x) is what scanner m emits in column
m + i.  After column m-1 the list of the m scanner states is a "start list".  Let S be the set of lists reachable
from the start lists by feeding further columns.  If no list of S emits a 1 from the top scanner later than e
columns into an all-zero tail, then

        x < 2^L and L >= m   implies   F^m(x) < 2^(L + e - m).

Parts:
  0. the tick used here is the one in Lean: values printed by Lean on the Mac Studio (2026-12-24), the four block
     rules that determine G, and the identities F(2y+1) = G(y), F(4y) = F(4y+2) = 1 + 2 G(y);
  1. S and e for windows m = 18, 19, 20, 21, with one witness word for each worst list (checked with the real tick);
  2. the column picture equals F^m on random numbers (so part 1 is about the real machine);
  3. directly, with no column picture: F^21(x) < 2^(L-1) for every x < 2^L, L = 21 and 22;
  4. random long words up to 400 cells;
  5. every x < 2^20 ends in {0, 1} or {15, 29, 58, 117, 30, 59}, and the largest entry tick by width.
"""
import random, sys, time
sys.path.insert(0, "claude/machines")
from show import dec, step

T = dec(14247, 3)
assert T == {(0, 0): (1, 1), (0, 1): (2, 0), (1, 0): (2, 1), (1, 1): (2, 1), (2, 0): (2, 0), (2, 1): (0, 1)}
F = lambda x: step(T, 3, x)
def Fm(x, m):
    for _ in range(m): x = F(x)
    return x
t0 = time.time()

print("0. the tick and G")
LEAN_TICK = [1, 0, 1, 7, 15, 14, 15, 1, 29, 28, 29, 7, 3, 2, 3, 29]          # #eval (List.range 16).map (tick 14247)
LEAN_G = [0, 7, 14, 1, 28, 7, 2, 29, 56, 63, 14, 57, 4, 63, 58, 5, 112, 119, 126, 113, 28, 119, 114, 29, 8, 15, 126, 9,
          116, 15, 10, 117, 224, 231, 238, 225, 252, 231, 226, 253]         # #eval (List.range 40).map G
def G(x):
    """The scanner started in C (state 2), every output cell kept."""
    q, out, i = 2, 0, 0
    while x or q != 2:
        q, o = T[(q, x & 1)]; out |= o << i; x >>= 1; i += 1
    return out
assert [F(x) for x in range(16)] == LEAN_TICK and [G(x) for x in range(40)] == LEAN_G
N0 = 1 << 13
assert G(0) == 0 and all(G(2*x) == 2*G(x) and G(4*x+3) == 4*G(x) + 1 and G(4*x+1) == 8*G(x//2) + 7 for x in range(N0))
assert all(F(2*y+1) == G(y) and F(4*y) == 1 + 2*G(y) == F(4*y+2) for y in range(N0))
assert all(F(x) == G(2*x+1) >> 2 for x in range(N0)) and all(G(x) & 1 == x & 1 for x in range(N0))
def G4(x): return G(G(G(G(x))))
print("   tick and G equal the Lean values; G obeys 0->0, 11->10, 100->111, 101->111; F(2y+1) = G(y), F(4y) = F(4y+2) = 1 + 2G(y)")
print("   odd five-cell starts whose low five cells are 23 after four ticks of G:", [r for r in range(1, 32, 2) if G4(r) & 31 == 23])

def col(s, b):
    """One column through the stack: returns the new state list and the top scanner's output."""
    t = []
    for q in s:
        nq, o = T[(q, b)]; t.append(nq); b = o
    return tuple(t), b

def window(m):
    level = {(): 0}
    for k in range(m):                                   # scanner k+1 starts in A at column k
        new = {}
        for s, x in level.items():
            for b in (0, 1):
                t = col(s + (0,), b)[0]
                if t not in new: new[t] = x | (b << k)
        level = new
    info = {s: (x, m) for s, x in level.items()}         # list -> one input word reaching it, and its length
    frontier = list(info); rounds = 0
    while frontier:
        nxt = []
        for s in frontier:
            x, L = info[s]
            for b in (0, 1):
                t = col(s, b)[0]
                if t not in info: info[t] = (x | (b << L), L + 1); nxt.append(t)
        frontier = nxt; rounds += 1
    tail = {(2,) * m: 0}
    def tl(s):
        path = []
        while s not in tail:
            t, b = col(s, 0); path.append((s, b)); s = t
        v = tail[s]
        for s0, b in reversed(path):
            v = v + 1 if v > 0 else (1 if b else 0); tail[s0] = v
        return v
    e = max(tl(s) for s in info)
    return len(level), info, tail, e, rounds

print("1. windows")
for m in (18, 19, 20, 21):
    nstart, info, tail, e, rounds = window(m)
    worst = [s for s in info if tail[s] == e]
    # a witness word whose top cell is 1, if one exists
    wit = sorted((info[s] for s in worst), key=lambda p: (p[0].bit_length() != p[1], p[1]))[0]
    x, L = wit
    y = Fm(x, m)
    assert y.bit_length() == L + e - m, (m, x, L)
    print(f"   m = {m}: {nstart} start lists, {len(info)} reachable lists, longest input needed {max(L for _, L in info.values())} cells,"
          f" e = {e}, so F^{m}(x) < 2^(L {e - m:+d})")
    print(f"      attained: x = {x} ({x.bit_length()} cells, L = {L}) has F^{m}(x) of {y.bit_length()} cells")
    if m == 21: assert e == 20 and len(info) == 318514
    if m == 20: assert e == 20
    if m == 19: assert e == 20
    if m == 18: assert e == 18 and len(info) == 87444
S21, tail21 = info, tail

print("2. the column picture against the real tick")
random.seed(14247)
def model(x, L, m):
    s = (); out = 0
    for k in range(L + 4 * m + 8):
        if len(s) < m: s = s + (0,)
        s, o = col(s, (x >> k) & 1)
        if k >= m: out |= o << (k - m)
    assert s == (2,) * m
    return out
for m in (1, 2, 5, 19, 20, 21):
    for _ in range(150):
        L = random.randint(1, 90); x = random.getrandbits(L)
        assert model(x, L, m) == Fm(x, m), (m, x)
print("   900 random words up to 90 cells, windows 1, 2, 5, 19, 20, 21: the picture gives F^m exactly")

try:
    import numpy as np
except ImportError:
    np = None
if np is not None:
    NS = np.zeros((3, 256), dtype=np.uint64); OB = np.zeros((3, 256), dtype=np.uint64)
    for q in range(3):
        for v in range(256):
            s, o = q, 0
            for i in range(8):
                s, bit = T[(s, (v >> i) & 1)]; o |= bit << i
            NS[q, v] = s; OB[q, v] = o
    def Fvec(x):
        s = np.zeros(x.shape, dtype=np.uint64); out = np.zeros(x.shape, dtype=np.uint64)
        for k in range(7):
            v = (x >> np.uint64(8 * k)) & np.uint64(255)
            out |= OB[s, v] << np.uint64(8 * k); s = NS[s, v]
        return out >> np.uint64(1)
    xs = np.array([random.getrandbits(40) for _ in range(20000)], dtype=np.uint64)
    assert all(int(a) == F(int(b)) for a, b in zip(Fvec(xs), xs))
    print("3. directly on numbers")
    for L in (21, 22):
        worst = 0
        for a in range(0, 1 << L, 1 << 20):
            x = np.arange(a, a + (1 << 20), dtype=np.uint64)
            for _ in range(21): x = Fvec(x)
            worst = max(worst, int(x.max()))
        assert worst < 1 << (L - 1)
        print(f"   every x < 2^{L}: F^21(x) < 2^{L-1}  (largest has {worst.bit_length()} cells)")

print("4. random long words")
for L in (24, 32, 48, 64, 96, 128, 200, 400):
    worst = -99
    for _ in range(300):
        x = random.getrandbits(L) | (1 << (L - 1))
        worst = max(worst, Fm(x, 21).bit_length() - L)
    assert worst <= -1
    print(f"   {L} cells, 300 random words with the top cell set: largest change of width after 21 ticks {worst}")

if np is not None:
    print("5. below 2^20")
    CYC = np.array([0, 1, 15, 29, 58, 117, 30, 59], dtype=np.uint64)
    assert F(0) == 1 and F(1) == 0 and [F(v) for v in (15, 29, 58, 117, 30, 59)] == [29, 58, 117, 30, 59, 15]
    x = np.arange(1 << 20, dtype=np.uint64); n = np.array([int(v).bit_length() for v in range(1 << 20)])
    mu = np.full(x.shape, -1, dtype=np.int64); cur = x.copy()
    for t in range(200):
        hit = np.isin(cur, CYC) & (mu < 0); mu[hit] = t
        if (mu >= 0).all(): break
        cur = Fvec(cur)
    assert (mu >= 0).all()
    by = [int(mu[n == w].max()) for w in range(1, 21)]
    assert all(by[w - 1] <= 2 * w + 3 for w in range(1, 21))
    print("   every x < 2^20 reaches {0, 1} or the six-cycle; largest entry tick by width 1..20:", by)
    print(f"   largest entry tick below 2^20: {int(mu.max())}")
print(f"done in {round(time.time() - t0)} s")
