#!/usr/bin/env python3
"""Two looks at the record climbers of notes/1494-budget.md (56 bits: 145 ticks on Q; 48 bits: 125 ticks).
Q = SGG SGG SGGG SGGG SGGG: 18 ticks, 3 bits, so 21 columns in fixed columns (column = position + tick).

  python3 -B claude/review/checks/merged-search/climber.py band        where the diagram of states and bits repeats under
                                                                       Q's own shift (18 ticks, 21 columns), below the top
  python3 -B claude/review/checks/merged-search/climber.py influence   first tick at which flipping one input bit changes the width
"""
import sys
from strip import NEXT, OUT, START, F
RECORDS = ((0xcc431e79725be3, 56), (0xfb8efda90c9c, 48))
Q = "SGGSGGSGGGSGGGSGGG"

def run(x, T):
    rows, states = [], []
    for _ in range(T):
        q, y, st, i = START, 0, [], 0
        while x >> i or q:
            st.append(q); b = (x >> i) & 1; y |= OUT[q][b] << i; q = NEXT[q][b]; i += 1
        st.append(q); rows.append(x); states.append(st); x = y >> 1
    return rows, states

def mode_band():
    x, n = RECORDS[0]; T = 170; rows, states = run(x, T); width = [r.bit_length() for r in rows]
    moves = "".join("G" if width[t + 1] > width[t] else "S" for t in range(T - 1))
    k = next(k for k in range(T - 1) if moves[k] != Q[k % 18])
    print(f"input {x:#x}: follows Q for {k} ticks, peak width {max(width)} at tick {width.index(max(width))}")
    def cell(c, t):
        p = c - t
        if p < 0: return None
        return (states[t][p] if p < len(states[t]) else START, (rows[t] >> p) & 1)
    print("tick: lowest column from which states and bits equal those 18 ticks and 21 columns earlier, up to the top")
    for t in range(18, 157, 6):
        top = t + width[t] - 1; c = top + 3
        while c >= t and c - 21 >= t - 18 and cell(c, t) == cell(c - 21, t - 18): c -= 1
        print(f"  t={t:3d}  eraser at {t:3d}  band from {c + 1:3d}  top {top:3d}  depth {top - c:3d}  width {width[t]}")

def mode_influence():
    for x, n in RECORDS:
        T = 260
        def widths(y):
            w = []
            for _ in range(T): w.append(y.bit_length()); y = F(y)
            return w
        base = widths(x); first = []
        for c in range(n - 1):
            w = widths(x ^ (1 << c)); first.append(next((t for t in range(T) if w[t] != base[t]), None))
        seen = [d for d in first if d is not None]
        print(f"input {x:#x} ({n} bits): first tick at which flipping bit c changes the width, c = 0..{n - 2}:")
        print("   " + " ".join("-" if d is None else str(d) for d in first))
        print(f"   latest first effect: tick {max(seen)}; no effect in {T} ticks: bits {[c for c, d in enumerate(first) if d is None]}")

if __name__ == "__main__":
    mode_influence() if sys.argv[1:] == ["influence"] else mode_band()
