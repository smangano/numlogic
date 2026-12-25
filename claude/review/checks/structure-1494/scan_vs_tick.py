"""Is the top of the tick ever above the top of the plain scan from the same row?  (notes/1494-columns.md, Section 6)

    python3 -B scan_vs_tick.py        3 s

The tick is the plain scan followed by dropping the lowest bit; in fixed columns it erases one more column per
tick.  If erasing could only slow the top, the plain scan would dominate the tick.  It does not.
"""
import random
random.seed(5)
def scan_cols(bits, lo):
    """bits: dict column->bit; scan from column lo in state A; returns new dict (in place) and top column"""
    s = 0; c = lo
    top = max((k for k, v in bits.items() if v), default=lo - 1)
    while c <= top or s:
        b = bits.get(c, 0); o = b if s == 0 else 1 - b
        bits[c] = o; s = 0 if o == 0 else (s + 1) % 3; c += 1
    return max((k for k, v in bits.items() if v), default=-1)
worse = 0; maxlead = 0; tested = 0; ex = None
for trial in range(4000):
    n = random.choice([8, 12, 16, 24, 32])
    x = random.getrandbits(n) | (1 << (n - 1))
    f = {c: (x >> c) & 1 for c in range(n)}; s = dict(f)
    for t in range(3 * n):
        tf = scan_cols(f, t); f.pop(t, None)
        for c in [c for c in f if c <= t]: f.pop(c)
        ts = scan_cols(s, 0)
        tested += 1
        if tf < 0: break
        if tf > ts:
            worse += 1
            if tf - ts > maxlead: maxlead = tf - ts; ex = (hex(x), t + 1, tf, ts)
print("comparisons", tested, " tick top above plain-scan top:", worse, " largest lead", maxlead, ex)
