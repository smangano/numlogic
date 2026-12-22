"""Width profile of the open machines: how far above the start width an orbit goes.
A regular relation with finite images needs width(orbit) <= width(start) + c."""
import sys
sys.path.insert(0, "../machines")
from show import dec
def mk(code):
    T = dec(code, 3)
    rows = [T[q, b] for q in range(3) for b in range(2)]
    def tick(x):
        q = v = 0
        for i in range(x.bit_length() + 2):
            q, o = rows[2*q + ((x >> i) & 1)]
            if i and o: v |= 1 << (i-1)
        return v
    return tick
B = int(sys.argv[1]) if len(sys.argv) > 1 else 14
for code in [14252, 9450, 23649, 315,13820,40338,14031,40554,1494,13815,13814,40374,14247]:
    F = mk(code); out = []
    for lo in range(4, B+1, 2):
        worst = 0; wx = 0; longest = 0
        for x in range(1 << (lo-1), 1 << lo, max(1, (1 << (lo-1)) // 4096)):
            seen = {}; y = x; t = 0; m = 0
            while y not in seen and t < 100000:
                seen[y] = t; m = max(m, y.bit_length()); y = F(y); t += 1
            if m - lo > worst: worst, wx = m - lo, x
            longest = max(longest, t)
        out.append(f"L{lo}:+{worst}/{longest}")
    print(code, " ".join(out), flush=True)
