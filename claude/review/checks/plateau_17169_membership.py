"""Compare PR 19's eleven equality automata with directly computed plateaus.

First build and save Codex's automata from a PR 19 checkout:
    cd /path/to/PR19 && python3 -B - <<'PY'
    import sys, pickle; sys.path.insert(0, "claude/machines"); import plateau_17169 as Q
    e = d = Q.equality(); Ds = [d]
    for m in range(2, 12): d, _ = Q.backward(e, d); Ds.append(d)
    pickle.dump(Ds, open("/tmp/p19_dfas.pkl", "wb"))
    PY
Then from the numlogic root:  python3 -B claude/review/checks/plateau_17169_membership.py
Tests random F^2 images of 40-400 bits and hill-climbed images with long
plateaus; reports any y where "automaton m accepts" differs from
"the score stays equal for m double ticks".
"""
import sys, random, time, pickle
sys.path.insert(0, "claude/review/checks"); sys.path.insert(0, "claude/machines")
from score_17169_check import F, P
Ds = pickle.load(open("/tmp/p19_dfas.pkl", "rb"))
def read(d, x):
    q = 0
    while x:
        x, b = divmod(x, 2); q = d[q][b]
    return d[q][2]
def plateau(y, kmax=40):
    p = P(y); z = y; k = 0
    while k < kmax:
        z = F(F(z))
        if P(z) != p: return k
        k += 1
    return k
def fixfib(d):
    out = 0; prev = 0; i = 0
    while d >> i:
        b = (d >> i) & 1
        if b and prev: b = 0
        out |= b << i; prev = b; i += 1
    return out
SEVEN = {0, 15, 27, 30, 54, 60, 108}
r = random.Random(11)
bad = []; tested = 0; hist = {}; t0 = time.time(); maxbits = 0
def test(y):
    global tested, maxbits
    k = plateau(y); tested += 1; maxbits = max(maxbits, y.bit_length())
    hist[min(k, 11)] = hist.get(min(k, 11), 0) + 1
    for m in range(1, 12):
        acc = read(Ds[m - 1], y)
        if acc != (k >= m):
            bad.append((y, k, m, acc))
    return k
# random images
for bits in (40, 64, 100, 200, 400):
    for _ in range(1500):
        test(F(3 * fixfib(r.getrandbits(bits))))
# climbed images, with every intermediate step tested
for bits in (36, 44, 56, 72, 100, 140):
    for restart in range(25):
        d = fixfib(r.getrandbits(bits) | (1 << (bits - 1)))
        cur = test(F(3 * d))
        for it in range(250):
            d2 = d
            for _ in range(r.randint(1, 3)):
                d2 ^= 1 << r.randrange(bits)
            d2 = fixfib(d2 | (1 << (bits - 1)))
            k = test(F(3 * d2))
            if k >= cur: d, cur = d2, k
print("tested", tested, "images up to", maxbits, "bits; plateau histogram", dict(sorted(hist.items())))
print("disagreements between Codex's automata and the direct plateau:", len(bad), bad[:5], "%.0fs" % (time.time() - t0))
