"""Carry-free analogue: the Collatz-type map on F_2[x] (polynomials = Python ints, + is XOR).

    T_m(f) = f / x                 if f(0) = 0
           = (m*f + 1) / x         if f(0) = 1          (m(0) = 1)

m = x+1 is the analogue studied by Hicks-Mullen-Yucas-Zavislak (all orbits reach 1).
Adding a high bit to the input acts exactly as for integers (affine lifting), but with no carries.
"""
def clmul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        b >>= 1
    return r

def step(f, m):
    return f >> 1 if f & 1 == 0 else (clmul(m, f) ^ 1) >> 1

def classify(f, m, maxsteps=4000, maxdeg=400):
    seen = {}
    t = 0
    while t < maxsteps:
        if f in seen:
            return ('cycle', min(k for k in seen if seen[k] >= seen[f]) )
        seen[f] = t
        if f.bit_length() - 1 > maxdeg:
            return ('escapes', t)
        f = step(f, m); t += 1
    return ('undecided', t)

def name(m):
    return '+'.join(('x^%d' % i if i > 1 else ('x' if i == 1 else '1')) for i in range(m.bit_length() - 1, -1, -1) if m >> i & 1)

for m in (0b11, 0b101, 0b111, 0b1001, 0b1011, 0b1101, 0b1111):
    stats = {}
    first_escape = None
    for f in range(1, 1 << 12):
        kind, info = classify(f, m)
        key = kind if kind != 'cycle' else ('cycle through %d' % info if info <= 7 else 'other cycle')
        stats[key] = stats.get(key, 0) + 1
        if kind == 'escapes' and first_escape is None:
            first_escape = f
    print("m = %-14s deg %d :" % (name(m), m.bit_length() - 1), dict(sorted(stats.items())),
          "" if first_escape is None else " first escaping f = %d (%s)" % (first_escape, name(first_escape)))

# Look at one escaping orbit in detail: degrees along the orbit and parity pattern.
def detail(f, m, steps):
    degs, par = [], []
    for _ in range(steps):
        degs.append(f.bit_length() - 1); par.append(f & 1)
        f = step(f, m)
    return degs, par

for m, f in ((0b111, None), (0b101, None)):
    for g in range(1, 1 << 12):
        if classify(g, m)[0] == 'escapes':
            f = g; break
    if f is None:
        continue
    degs, par = detail(f, m, 3000)
    print("\nm = %s, f = %s: degree after 2^k steps:" % (name(m), name(f)),
          [degs[2 ** k] for k in range(1, 12) if 2 ** k < len(degs)])
    print("  odd-step fraction over 3000 steps: %.4f" % (sum(par) / len(par)))
    print("  parity word (first 96 steps):", ''.join(map(str, par[:96])))
