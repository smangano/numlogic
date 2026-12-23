import sys
sys.path.insert(0, "/home/user/numlogic/claude/machines")
from show import dec, step
from rem import peel, END
T = dec(13814, 3); F = lambda x: step(T, 3, x)
P = (29, 10, 23, 9, 20, 27)
def run(x, cap=200000):
    """ticks to the first exact ending, largest width, width at the ending, blocks at the ending"""
    w0 = x.bit_length(); mx = w0
    for t in range(cap):
        r = peel(x)
        if r is not None:
            w, i, u = r
            if u < 2 or u == END[i]:
                return t, mx, x.bit_length(), 1 + len(w)
        x = F(x); mx = max(mx, x.bit_length())
    return None
def fam(name, make, Ks):
    print(name)
    for K in Ks:
        row = []
        for ph in range(6):
            u = make(K); x = P[ph] + 32 * u
            t, mx, wend, blocks = run(x)
            row.append(f"{mx - x.bit_length():+4d}/{t:4d}")
        print(f"  K={K:4d} width {make(K).bit_length()+5:4d}: growth/ticks by phase: " + "  ".join(row))
Ks = [4, 8, 16, 32, 64, 128, 256, 512, 1000]
fam("pure run 1^K 0 1 (low first)", lambda K: ((1 << K) - 1) | (1 << (K + 1)), Ks)
fam("pure run 1^K", lambda K: (1 << K) - 1, Ks)
fam("thinned (10)^K 1", lambda K: sum(1 << (2 * i) for i in range(K + 1)), Ks)
fam("(1011)^K 1", lambda K: sum(0b1101 << (4 * i) for i in range(K)) | (1 << (4 * K)), Ks)
fam("zero fuel 0^K 1001", lambda K: 9 << K, Ks)
fam("zero fuel 0^K 1", lambda K: 1 << K, Ks)
