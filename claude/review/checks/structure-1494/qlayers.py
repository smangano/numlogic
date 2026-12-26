"""Layered tops (notes/1494-columns.md, Section 11.11): which states arrive at a fixed depth below the top during a
stay on Q, for the real rows of qrows-two-periods.txt.

    python3 -B qlayers.py qrows-two-periods.txt MINSTAY TICKS      (60 54: 20 s; 100 90: 2 s)

For every row that stays at least MINSTAY ticks, and every depth d (bits below the current top), it records the state
(A, B, C) that the scan brings to the bit at depth d at each of the first TICKS ticks, and prints how many different
such words occur, by depth.  One word for all rows means the part above depth d is a fixed converter fed by one fixed
word.  It also prints the word at depth 20 and its smallest period.
"""
import sys
TABLE = (((0, 0), (1, 1)), ((2, 1), (0, 0)), ((0, 1), (0, 0)))    # state, bit -> next state, output
PER = "SGGSGGSGGGSGGGSGGG"

def scan_states(x):
    q, y, st, n = 0, 0, [], x.bit_length()
    for i in range(n):
        st.append(q); q, b = TABLE[q][(x >> i) & 1]; y |= b << i
    j = n
    while q:
        q, b = TABLE[q][0]; y |= b << j; j += 1
    return y, st

def word_at_depth(x, d, T):
    out = []
    for t in range(T):
        n = x.bit_length(); y, st = scan_states(x)
        out.append("ABC"[st[n - 1 - d]])
        z = y >> 1
        assert z.bit_length() - n == (1 if PER[t % 18] == "G" else -2), "row leaves Q before TICKS"
        x = z
    return "".join(out)

def main():
    minstay, T = int(sys.argv[2]), int(sys.argv[3])
    rows = [(int(s), int(h, 16)) for w, s, h in (l.split() for l in open(sys.argv[1]))]
    sel = [x for s, x in rows if s >= minstay]
    assert minstay >= T
    print(f"{len(sel)} rows staying at least {minstay} ticks; distinct words arriving at depth d over {T} ticks:")
    print(" ".join(f"{d}:{len({word_at_depth(x, d, T) for x in sel})}" for d in list(range(16, 31)) + [35, 40, 50, 60]))
    w = word_at_depth(sel[0], 20, T)
    per = next((p for p in range(1, len(w)) if all(w[i] == w[i + p] for i in range(len(w) - p))), None)
    print(f"word at depth 20: {w}  (smallest period {per})")

if __name__ == "__main__":
    main()
