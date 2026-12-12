"""Random-derivation check that the two alternative encodings simulate w -> ceil(9w/8) on w mod 8 in {0,7}."""
import random, sys

DIG = {'a': (2, 0), 'b': (2, 1)}
DIG.update({ch: (9, j) for j, ch in enumerate("pqrstuvwx")})
DIG.update({ch: (8, i) for i, ch in enumerate("ABCDEFGH")})
LEAD = {'c': 1}
LEAD.update({str(i): i for i in range(1, 8)})

def value(s):
    assert s[0] in LEAD and s[-1] == 'd', s
    v = LEAD[s[0]]
    for ch in s[1:-1]:
        m, t = DIG[ch]
        v = m * v + t
    return v

def load(path):
    dyn, aux = [], []
    for line in open(path):
        line = line.strip()
        if '->|' in line:
            dyn.append(tuple(t.strip() for t in line.split('->|')))
        elif '->=' in line:
            aux.append(tuple(t.strip() for t in line.split('->=')))
    return dyn, aux

def run(s, dyn, aux, rng, limit=10**6):
    trace = []
    for _ in range(limit):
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
        if isdyn:
            trace.append((before, value(s)))
        else:
            assert value(s) == before, ("aux rule changed value", l, r)
    raise RuntimeError("step limit")

def pair_orbit(w):
    out = []
    while w % 8 in (0, 7):
        w2 = (9 * w + (1 if w % 8 == 7 else 0)) // 8
        out.append((w, w2)); w = w2
    return out

def enc_bin(w):
    return 'c' + bin(w)[3:].replace('0', 'a').replace('1', 'b') + 'd'

def enc_oct(w):
    o = oct(w)[2:]
    return o[0] + ''.join("ABCDEFGH"[int(ch)] for ch in o[1:]) + 'd'

rng = random.Random(7)
seeds = list(range(8, 4000)) + [rng.randrange(8, 8 ** 12) for _ in range(400)] + [3640, 198535, 5545023, 4281226692487]
for path, enc in ((sys.argv[1], enc_bin), (sys.argv[2], enc_oct)):
    dyn, aux = load(path)
    n = 0
    for w in seeds:
        trace = run(enc(w), dyn, aux, rng)
        assert trace == pair_orbit(w), (path, w, trace[:3], pair_orbit(w)[:3])
        n += 1
    print(path.split('/')[-1], ": simulated correctly on", n, "random derivations; rules:", len(dyn), "+", len(aux))
