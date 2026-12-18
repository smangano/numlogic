"""Random-derivation check of the two no-11 systems against the arithmetic map with a phase."""
import random, sys
DIG = {'a': (2, 0), 'b': (2, 1), 'e': (3, 0), 'f': (3, 1), 'g': (3, 2)}
DIG.update({ch: (9, j) for j, ch in enumerate("pqrstuvwx")})
DIG.update({ch: (8, i) for i, ch in enumerate("ABCDEFGH")})
LEAD = {'c': 1, 'L': 0}
PHASE = {'d': 0, 'y': 0, 'z': 1}

def value(s):
    v = LEAD[s[0]]
    for ch in s[1:-1]:
        m, t = DIG[ch]
        v = m * v + t
    return v, PHASE[s[-1]]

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

def orbit_w(w):                       # labels: 0 if w%8==0, 1 if w%8==7; no two consecutive 1s
    out, ph = [], 0
    while True:
        if w % 8 == 0: nxt = (9 * w // 8, 0)
        elif w % 8 == 7 and ph == 0: nxt = ((9 * w + 1) // 8, 1)
        else: return out
        out.append(((w, ph), nxt)); w, ph = nxt

def orbit_u(u):                       # u = w - 3: 8q+5 -> 9q+6 (label 0), 8q+4 -> 9q+5 (label 1)
    out, ph = [], 0
    while True:
        if u % 8 == 5: nxt = (9 * (u // 8) + 6, 0)
        elif u % 8 == 4 and ph == 0: nxt = (9 * (u // 8) + 5, 1)
        else: return out
        out.append(((u, ph), nxt)); u, ph = nxt

rng = random.Random(11)
def enc_w(w): return 'c' + bin(w)[3:].replace('0', 'a').replace('1', 'b') + 'd'
def enc_u(u): return 'L' + ''.join("ABCDEFGH"[int(ch)] for ch in oct(u)[2:]) + 'y'
seeds_w = list(range(8, 5000)) + [rng.randrange(8, 8 ** 12) for _ in range(400)] + [391, 1927, 7 * 8 ** 9]
seeds_u = [w - 3 for w in seeds_w]
for path, enc, orb, seeds in ((sys.argv[1], enc_w, orbit_w, seeds_w), (sys.argv[2], enc_u, orbit_u, seeds_u)):
    dyn, aux = load(path); n = 0; longest = 0
    for s in seeds:
        tr = run(enc(s), dyn, aux, rng)
        assert tr == orb(s), (path, s, tr[:3], orb(s)[:3])
        n += 1; longest = max(longest, len(tr))
    print(path.split('/')[-1], ": simulated correctly on", n, "random derivations; longest run", longest, "; rules", len(dyn), "+", len(aux))
# cross-check the two coordinates against each other and against the README example 391 -> labels 101
assert [b[1] for a, b in orbit_w(391)][:3] == [1, 0, 1], orbit_w(391)
assert all(len(orbit_w(w)) == len(orbit_u(w - 3)) for w in range(8, 200000))
print("w and u = w-3 forms agree for 8 <= w < 200000; 391 gives labels 1,0,1")
