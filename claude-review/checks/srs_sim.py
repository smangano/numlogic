"""Check that the rewriting systems simulate the arithmetic maps they are meant to.

Alphabet (same letters as Yolcu-Aaronson-Heule's repository):
  c = left end (the leading 1), d = right end,
  a,b = binary digits 0,1 (x -> 2x, 2x+1), e,f,g = ternary digits 0,1,2 (x -> 3x+i).
A string c u d denotes the number obtained by applying the digits of u left to right to 1.
"""
import random, sys

DIG = {'a': (2, 0), 'b': (2, 1), 'e': (3, 0), 'f': (3, 1), 'g': (3, 2)}

def value(s):
    assert s[0] == 'c' and s[-1] == 'd'
    v = 1
    for ch in s[1:-1]:
        m, t = DIG[ch]
        v = m * v + t
    return v

def encode(n):
    return 'c' + ''.join('ab'[int(ch)] for ch in bin(n)[3:]) + 'd'

def load(path):
    dyn, aux = [], []
    for line in open(path):
        line = line.strip()
        if not line:
            continue
        if '->|' in line:
            l, r = [t.strip() for t in line.split('->|')]
            dyn.append((l, r))
        else:
            l, r = [t.strip() for t in line.split('->=')]
            aux.append((l, r))
    return dyn, aux

def run(s, dyn, aux, rng, limit=10**6):
    """Random rewriting strategy. Returns the list of values after each dynamic step."""
    trace = []
    for _ in range(limit):
        moves = []
        for l, r in dyn:                       # dynamic rules: only as a suffix
            if s.endswith(l):
                moves.append((len(s) - len(l), l, r, True))
        for l, r in aux:                       # auxiliary rules: anywhere
            i = s.find(l)
            while i >= 0:
                moves.append((i, l, r, False))
                i = s.find(l, i + 1)
        if not moves:
            return trace, s
        i, l, r, isdyn = rng.choice(moves)
        before = value(s)
        s = s[:i] + r + s[i + len(l):]
        if isdyn:
            trace.append((before, value(s)))
        else:
            assert value(s) == before, "auxiliary rule changed the value"
    raise RuntimeError("step limit")

def T(n):
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2

def pair_orbit(w):
    out = []
    while w % 8 in (0, 7):
        w2 = (9 * w + (1 if w % 8 == 7 else 0)) // 8
        out.append((w, w2)); w = w2
    return out

def shortgap_orbit(n):
    """T-orbit, stopped at the first odd value that is 5 mod 8 or has fewer than four bits."""
    out = []
    while not (n % 2 == 1 and (n % 8 == 5 or n < 8)):
        out.append((n, T(n))); n = T(n)
    return out

rng = random.Random(1)
dyn, aux = load(sys.argv[1])
tests = 0
for w in list(range(8, 3000)) + [rng.randrange(8, 8**12) for _ in range(300)] + [3640, 198535, 5545023]:
    for _ in range(2):
        trace, final = run(encode(w), dyn, aux, rng)
        expect = pair_orbit(w)
        assert trace == expect, (w, trace[:3], expect[:3])
        tests += 1
print(sys.argv[1], ": aligned-pair system simulated correctly on", tests, "random derivations")

dyn, aux = load(sys.argv[2])
tests = 0
for n in list(range(2, 3000)) + [rng.randrange(8, 2**40) for _ in range(300)]:
    trace, final = run(encode(n), dyn, aux, rng)
    expect = shortgap_orbit(n)
    assert trace == expect, (n, trace[:4], expect[:4])
    tests += 1
print(sys.argv[2], ": short-gap system simulated correctly on", tests, "random derivations")
