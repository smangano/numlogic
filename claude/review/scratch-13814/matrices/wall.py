"""The lowest wall as an autonomous system.

Lower domain = the h cells below the first frozen-position zero ("wall").  One tick: scan the lower domain from the
start state; if state B arrives at the wall it fills it, the next cell (a 1) is kept and the wall reappears 2 cells up,
so the lower domain gains the cells 1,1; otherwise the wall stays.  The lowest cell always leaves.
"""
import random, builtins
_p = builtins.print; builtins.print = lambda *a, **k: None
from lemmas import crystal
builtins.print = _p
from srs import NX, Q
from collections import Counter

def tick(i, cells):
    """cells: list of bits (low first) of the lower domain at phase i.  Returns (new phase, new cells, advanced?)."""
    s = 'AB'[Q[i]]; out = []
    for b in cells:
        n, o = NX[(s, str(b))]; out.append(int(o)); s = n
    out = out[1:]
    if s == 'B': return (i + 1) % 6, out + [1, 1], True
    return (i + 1) % 6, out, False

def valid(i, cells):
    off = 0 if i % 2 else 1
    return all(cells[j] == 1 for j in range(off, len(cells), 2)) and (len(cells) % 2) == off

def cbits(i, k):
    c = crystal(i, k); return [(c >> j) & 1 for j in range(k)]

if __name__ == "__main__":
    # 1. closure: validity is preserved, and the wall position parity stays right
    random.seed(11); bad = 0; n = 0
    for _ in range(20000):
        i = random.randrange(6); h = random.randrange(1, 40)
        off = 0 if i % 2 else 1
        if h % 2 != off: h += 1
        cells = [1 if (j % 2) == off else random.randrange(2) for j in range(h)]
        assert valid(i, cells)
        j, c2, adv = tick(i, cells); n += 1
        if not valid(j, c2): bad += 1
    print(f"lower domain stays valid after a tick: {n} checks, {bad} failures")
    # 2. crystal-covered classes: (phase, h mod 10, last 3 cells); follow until the class repeats
    drift = {}; closed = True
    for i in range(6):
        off = 0 if i % 2 else 1
        for h in range(40, 50):
            if h % 2 != off: continue
            for last in range(8):
                cells = cbits(i, h - 3) + [(last >> k) & 1 for k in range(3)]
                if not valid(i, cells): continue
                key = (i, h % 10, last); seen = {}; ii, cc = i, cells; t = 0
                while True:
                    hh = len(cc)
                    if hh < 6: drift[key] = ('fell to the bottom', t); break
                    if cc[:hh - 3] != cbits(ii, hh - 3): closed = False; drift[key] = ('left the crystal regime', t); break
                    st = (ii, hh % 10, cc[-3] + 2 * cc[-2] + 4 * cc[-1])
                    if st in seen:
                        t0, h0 = seen[st]; drift[key] = (hh - h0, t - t0); break
                    seen[st] = (t, hh); ii, cc, adv = tick(ii, cc); t += 1
                    if t > 5000: drift[key] = ('no repeat', t); break
    print("wall on crystal: classes", len(drift), "| regime closed:", closed)
    print("net change of wall height per cycle -> classes:", dict(Counter(str(v[0]) for v in drift.values())))
    print("cycle lengths:", dict(Counter(v[1] for v in drift.values() if isinstance(v[0], int))))
    # 3. random lower domains: how high can the wall get above its start, and where does it end up
    random.seed(12); res = Counter(); maxgain = 0
    for _ in range(4000):
        i = random.randrange(6); h = random.randrange(6, 120)
        off = 0 if i % 2 else 1
        if h % 2 != off: h += 1
        cells = [1 if (j % 2) == off else random.randrange(2) for j in range(h)]
        h0 = h; ii, cc = i, cells
        for t in range(40 * h0 + 400):
            ii, cc, adv = tick(ii, cc)
            maxgain = max(maxgain, len(cc) - h0)
            if len(cc) < 3: break
        res['fell to the bottom' if len(cc) < 3 else f'height {len(cc)} after {40*h0+400} ticks'] += 1
    print("random lower domains:", dict(list(res.most_common(6))), "| largest height gain", maxgain)
