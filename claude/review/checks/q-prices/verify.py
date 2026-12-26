"""Exact check, standard library only: no additive price of PR 86's level-3 reader can fall on every successful
period of REAL inputs of table 1494 while it stays bounded below on real words.  Two certificates:

  REAL   lower bound assumed on all words of real inputs: 11 real periods (inputs of 23 to 28 bits), three loops;
  START  lower bound assumed only on real words that start a successful period: 26 real periods (13 to 31 bits),
         one loop.

For each certificate the script recomputes every period from its input, checks the exact balance
sum(weight * (items of image - items of word)) = sum(lam * loop walk), and proves that every loop can be repeated
without limit inside the domain (inputs b * 2^N, an argument by eventual periodicity; see README.md).
Run from the repository root:  python3 -B claude/review/checks/q-prices/verify.py"""
from collections import Counter

CODE = 1494
ROW = [[CODE // 6 ** (2 * q + b) % 6 for b in range(2)] for q in range(3)]   # row = 2 * next state + written bit
A = 0
WAITS = [1, 0, 2, 1, 0, 2, 1, 0, 1, 0, 2, 1, 0, 1, 0, 2, 1, 0, 1, 0, 2]          # the 21 waits of Q (18 ticks)
ARR = [1]
for k in range(30): ARR.append(ARR[-1] + WAITS[k % 21])
letters = lambda s: tuple("ABC".index(c) for c in s)
name = lambda w: "".join("ABC"[s] for s in w)

def extend(w, bit):
    """column word of the next width: the word passes a cell holding the next input bit, then the fresh A's letter"""
    c, out = bit, []
    for s in w:
        r = ROW[s][c]; out.append(r >> 1); c = r & 1
    out.append(ROW[0][c] >> 1)
    return tuple(out)

def psi(w):
    """PR 85's step: pass a cell holding 0, append A, drop the leading As"""
    c, out = 0, []
    for s in w:
        r = ROW[s][c]; out.append(r >> 1); c = r & 1
    out.append(A)
    i = 0
    while i < len(out) and out[i] == A: i += 1
    return tuple(out[i:])

def rule(w):
    """first letter not A, and the gap rule (distance 1 mod 3 forces B, 2 forces C, never 0)"""
    if not w or w[0] == A: return False
    last = None
    for i, s in enumerate(w):
        if s:
            if last is not None and (i - last) % 3 != s: return False
            last = i
    return True

def period(w):
    """image M(w) after 21 steps if w has a successful period (PR 86's Period: Rule w and a stay of 20 waits), else None"""
    if not rule(w): return None
    n, o, image = len(w), w, None
    for k in range(23):
        if k == 21: image = o
        if k < 22:
            if not o or len(o) + ARR[k] != n + 1 + k: return None
        elif o and len(o) + 20 > n + 1 + 22: return None
        o = psi(o)
    return image

def adv(m, a):
    """PR 86 level 3: the last two letters (short at the start), the bit (flips on B and C), the As read since then"""
    recent, bit, gap = m
    return ((a,) + recent)[:2], ROW[a][bit] & 1, gap + 1 if a == A else 0

START = ((), 0, 0)
def items(w, m=START, final=True):
    out = []
    for a in w: out.append((m, a)); m = adv(m, a)
    if final: out.append((m, None))
    return out, m

def real_word(x):
    """PR 85's word of the input x: its column word at its own width, first letter dropped, A appended;
    None unless that first letter is A"""
    y = ()
    for i in range(x.bit_length()): y = extend(y, x >> i & 1)
    return y[1:] + (A,) if y[0] == A else None

def family(b, need_start):
    """inputs b * 2^N.  A^N passes the cells of b in series; with the reader this is a finite system on the letters
    A, so its state is eventually periodic (preperiod mu, period pi).  For N >= mu the word of b * 2^(N + pi) is the
    word of b * 2^N with one more period inserted at a point where the reader memory is the same before and after.
    Returns the items of one inserted period (a closed walk) after checking that claim on N, N + pi, N + 2 pi."""
    d = b.bit_length(); cells = [b >> i & 1 for i in range(d)]
    seen, outs, m, j = {}, [], START, 0
    while True:
        s = A
        for i in range(d):
            r = ROW[s][cells[i]]; s = r >> 1; cells[i] = r & 1
        outs.append(s); j += 1                    # j letters A consumed; outs[t] is letter t of the column word
        if j >= 2: m = adv(m, s)                  # the reader starts at letter 1 (letter 0 is dropped)
        key = (tuple(cells), m)
        if key in seen: break
        seen[key] = j
        assert j < 50000, "no period"
    mu = seen[key]; pi = j - mu
    walk, back = items(outs[mu:j], m, final=False)
    assert back == m
    walk = Counter(walk)
    N = max(mu, 21)                               # N >= 21: the first 20 letters are the same for every member
    words = [real_word(b << (N + k * pi)) for k in range(3)]
    assert all(w is not None for w in words), "first letter is not A"
    base = Counter(items(words[0])[0])
    for k in (1, 2):
        grown = Counter(items(words[k])[0]); grown.subtract(base)
        assert +grown == Counter({e: k * c for e, c in walk.items()}) and not -grown, "not an inserted period"
    if need_start:
        assert all(period(w) is not None for w in words), "family member without a successful period"
        assert len({w[:20] for w in words}) == 1
    return walk, N, pi, name(outs[mu:j])

REAL = dict(domain="all words of real inputs", need_start=False,
    periods=[(3, 6575104), (2, 6468096), (2, 6961664), (1, 25679872), (5, 51087360), (2, 111214592), (1, 116388864),
             (1, 191840256), (2, 232509440), (3, 230078464), (2, 232565760)],
    loops=[(2, 4032), (1, 960), (1, 1301)])              # walks of (AAAACACB)^2, AAAACBBB, (AAABAAABACBACACB)^2
START_ONLY = dict(domain="real words that start a successful period", need_start=True,
    periods=[(1503853, 6944), (267759, 3475456), (455702, 6303744), (4054136, 6575104), (112102, 27803648),
             (3328087, 25679872), (2115772, 58245120), (714738, 53665792), (925057, 133539840), (729911, 244776960),
             (82652, 232509440), (2800302, 202246144), (2513494, 255121408), (4567372, 232565760), (1414441, 230306304),
             (1368517, 409503744), (1236094, 927465472), (158245, 818626560), (80387, 1808859136), (455702, 1845166080),
             (80387, 1638858752), (1762587, 1824227328), (1099053, 1824538624), (1893892, 1695039488),
             (613947, 1637793792), (1576403, 1872871424)],
    loops=[(1683309, 13576)])                             # walk of (AAAAAAACACBAAAAAAACBBBAAABACACAC)^2

def check(cert):
    total = Counter()
    widths = []
    for weight, x in cert["periods"]:
        w = real_word(x)
        assert w is not None, x
        image = period(w)
        assert image is not None, x
        assert len(image) == len(w) + 3
        widths.append(x.bit_length())
        total.update({e: weight * c for e, c in Counter(items(image)[0]).items()})
        total.subtract({e: weight * c for e, c in Counter(items(w)[0]).items()})
    for lam, b in cert["loops"]:
        walk, N, pi, block = family(b, cert["need_start"])
        total.subtract({e: lam * c for e, c in walk.items()})
        print("  loop weight %7d: inputs %d * 2^N repeat the %d letters %s every %d zeros (checked from N = %d)"
              % (lam, b, pi, block, pi, N))
    ok = not any(total.values())
    print("  %d real successful periods, inputs of %d to %d bits, weights %d to %d; exact balance: %s"
          % (len(widths), min(widths), max(widths), min(p[0] for p in cert["periods"]), max(p[0] for p in cert["periods"]), ok))
    return ok

if __name__ == "__main__":
    u, v = letters("CACACBAAAAAAACACBBBBACBA"), letters("CACACBAAAAAAACACBBBBAAAACAAA")   # PR 86's witnesses
    assert name(period(u)) == "CACACBAAAAAAACBAAAACACACAAA" and name(period(v)) == "CACACBAAAAAAACACBBBBACACBBBBBBA"
    cols, seen = {()}, {}
    for n in range(1, 29):                                   # every column word of every input with up to 28 bits
        cols = {extend(w, b) for w in cols for b in (0, 1)}
        if n in (24, 28): seen[n] = {w[1:] + (A,) for w in cols if w[0] == A}
    print("PR 86's witnesses: u is the word of a real input: %s; v: %s; U = word of 103387136: %s; V = word of 1654194176: %s"
          % (u in seen[24], v in seen[28], real_word(103387136) == period(u), real_word(1654194176) == period(v)))
    good = True
    for cert in (REAL, START_ONLY):
        print("Lower bound assumed on %s:" % cert["domain"])
        good &= check(cert)
    print("both certificates exact:" if good else "FAILED", good)
