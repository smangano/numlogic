"""Random-derivation check of a periodic-label system against the arithmetic map, plus the
elementary termination bound.

usage: srs_sim_periodic.py <word> <file.srs>
"""
import random, sys
from fractions import Fraction
word, path = sys.argv[1], sys.argv[2]
n = len(word)
MARK = "dzyxwvu"
DIG = {'a': (2, 0), 'b': (2, 1), 'e': (3, 0), 'f': (3, 1), 'g': (3, 2)}

def value(s):
    v = 1
    for ch in s[1:-1]:
        m, t = DIG[ch]
        v = m * v + t
    return v, MARK.index(s[-1])

def load(path):
    dyn, aux = [], []
    for line in open(path):
        line = line.strip()
        if '->|' in line: dyn.append(tuple(t.strip() for t in line.split('->|')))
        elif '->=' in line: aux.append(tuple(t.strip() for t in line.split('->=')))
    return dyn, aux

def run(s, dyn, aux, rng):
    trace = []
    for _ in range(10**6):
        moves = [(len(s) - len(l), l, r, True) for l, r in dyn if s.endswith(l)]
        for l, r in aux:
            i = s.find(l)
            while i >= 0:
                moves.append((i, l, r, False)); i = s.find(l, i + 1)
        if not moves:
            return trace
        i, l, r, isdyn = rng.choice(moves)
        before = value(s)
        s = s[:i] + r + s[i + len(l):]
        if isdyn: trace.append((before, value(s)))
        else: assert value(s) == before, (l, r)
    raise RuntimeError("limit")

def orbit(w, ph):
    out = []
    while w >= 8:                         # the string needs three digits after the leading 1
        lab = word[ph]
        if lab == "0" and w % 8 == 0: nxt = (9 * w // 8, (ph + 1) % n)
        elif lab == "1" and w % 8 == 7: nxt = ((9 * w + 1) // 8, (ph + 1) % n)
        else: break
        out.append(((w, ph), nxt)); w, ph = nxt
    return out

def enc(w, ph): return 'c' + bin(w)[3:].replace('0', 'a').replace('1', 'b') + MARK[ph]

# the 2-adic periodic points: in z = 2w+1, sigma = 1-2e, z_j = (sum_k 9^(n-1-k) 8^k sigma_{j+k}) / (9^n - 8^n)
den = 9**n - 8**n
pts = []
for j in range(n):
    num = sum(9**(n - 1 - k) * 8**k * (1 - 2 * int(word[(j + k) % n])) for k in range(n))
    z = Fraction(num, den)
    pts.append((z - 1) / 2)               # w-coordinate of the periodic point in phase j
assert all(p.denominator != 1 for p in pts), "periodic point is an integer"

def v2(x):
    c = 0
    while x % 2 == 0: x //= 2; c += 1
    return c

rng = random.Random(5)
dyn, aux = load(path)
seeds = [(w, ph) for w in range(8, 3000) for ph in range(n)]
seeds += [(rng.randrange(8, 8 ** 12), rng.randrange(n)) for _ in range(600)]
# seeds 2-adically close to the periodic points, so that long runs are exercised
for j in range(n):
    p = pts[j]
    for bits in (12, 24, 36, 48, 60):
        mod = 2 ** bits
        r = (p.numerator * pow(p.denominator, -1, mod)) % mod
        for hi in (1, 5, 77, 1234):
            seeds.append((r + hi * mod, j))
cnt = 0; longest = 0
for w, ph in seeds:
    tr = run(enc(w, ph), dyn, aux, rng)
    exp = orbit(w, ph)
    assert tr == exp, (w, ph, tr[:3], exp[:3])
    # elementary bound: number of steps <= (2-adic closeness of w to the periodic point)/3, rounded up
    p = pts[ph]
    close = v2(w * p.denominator - p.numerator)
    assert len(tr) <= close // 3 + 1, (w, ph, len(tr), close)
    cnt += 1; longest = max(longest, len(tr))
print(path.split('/')[-1], f": {cnt} random derivations agree with the arithmetic map; longest run {longest};",
      "periodic points (w-coordinate):", ", ".join(str(p) for p in pts), f"; rules {len(dyn)} + {len(aux)}")
