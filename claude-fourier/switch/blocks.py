"""How deep can two settings of one block of L digits agree?
Recursion: a <- T(T(a) + e*3^sigma).  From a context (a, sigma) reached by a random prefix of 12 digits,
run all 2^L settings of the next L digits and record, over all pairs with different outputs,
the largest 2-adic valuation of the difference of outputs.  Exact integers.
A parity-preserving toggle placed n ticks before the end changes the final value by valuation
(this depth) - n, so it needs depth >= n.   Run: python3 blocks.py"""
import random
def T(x): return x // 2 if x % 2 == 0 else (3 * x + 1) // 2
def run(a, sig, digits):
    for e in digits:
        sig += a % 2; x = T(a) + e * 3**sig
        sig += x % 2; a = T(x)
    return a, sig
def v2(n): return (n & -n).bit_length() - 1
random.seed(7)
# affine regime check: a difference of valuation v survives n <= v ticks as valuation v - n
for _ in range(200):
    c = random.randrange(1, 10**9); v = random.randint(3, 30); d = 2 * random.randrange(10**6) + 1
    x, y = c, c + (d << v)
    for n in range(1, v + 1):
        assert x % 2 == y % 2; x, y = T(x), T(y); assert v2(y - x) == v - n
print("checked: a difference of valuation v keeps equal parities and has valuation v-n after n <= v ticks")
print(" L | settings | largest depth over 40 contexts | median of the per-context largest depth | 2L")
for L in range(2, 15):
    best = []
    for _ in range(40):
        a, sig = run(0, 0, [1] + [random.randint(0, 1) for _ in range(11)])
        outs = sorted({run(a, sig, [(s >> i) & 1 for i in range(L)])[0] for s in range(1 << L)})
        # deepest agreement among distinct outputs: build a binary trie by low bits
        depth = 0; groups = [outs]
        while True:
            nxt = []
            for g in groups:
                z = [x for x in g if not (x >> depth) & 1]; o = [x for x in g if (x >> depth) & 1]
                if len(z) > 1: nxt.append(z)
                if len(o) > 1: nxt.append(o)
            if not nxt: break
            groups = nxt; depth += 1
        best.append(depth)
    best.sort()
    print("%2d | %5d | %2d | %2d | %2d" % (L, 1 << L, best[-1], best[len(best) // 2], 2 * L))
