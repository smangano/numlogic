"""The plain scan S of 1494 (start in A at the lowest bit, nothing dropped): how fast does the top of S^t(H) move?

    python3 -B plainscan.py T HMAX        e.g.  python3 -B plainscan.py 2048 255      (45 s)

For every odd H up to HMAX: gain of width per tick over T ticks (the top moves +2 or -1 columns per tick), the six
fastest and the three slowest.  In fixed columns the tick of 1494 is this scan followed by an eraser that moves up one
column per tick (notes/1494-budget.md, Section 7)."""
import sys
def S(x, q=0):
    y = 0; i = 0; n = x.bit_length()
    while i < n or q != 0:
        b = (x >> i) & 1
        o = b if q == 0 else 1 - b
        y |= o << i
        q = 0 if o == 0 else (q + 1) % 3
        i += 1
    return y
T = int(sys.argv[1])
best = []
for H in range(1, int(sys.argv[2]) + 1, 2):
    x = H
    w0 = x.bit_length()
    marks = {}
    moves = []
    for t in range(1, T + 1):
        y = S(x)
        moves.append("G" if y.bit_length() > x.bit_length() else "S")
        x = y
        if t in (64, 256, 1024, T):
            marks[t] = x.bit_length() - w0
    best.append((marks[T] / T, H, marks, "".join(moves[:60])))
best.sort(reverse=True)
for r, H, marks, mv in best[:6]:
    print(f"H={H:#x}: top gain per tick {r:.4f}  at {marks}  first moves {mv}")
print("slowest:")
for r, H, marks, mv in best[-3:]:
    print(f"H={H:#x}: top gain per tick {r:.4f}  at {marks}")
