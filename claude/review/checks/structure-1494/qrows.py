"""Real rows with long stays on Q, taken from the search by cases (notes/1494-columns.md, Section 11.10).

    ./qmerge WMAX WFROM word detail rows > rows.log     (WMAX = 52: 1 s)
    python3 -B qrows.py rows.log [MINSTAY [OUT]]

At every whole period after a word is eaten, each case holds a real row (Section 6).  The cells printed by qmerge
at a period start hold S(x), the scan of the row x before its lowest bit is dropped, so x = Sinv(printed) (scan.py).  For every such row this script
measures by plain ticks how long it follows Q from that period start, and checks the search against it:
  - for every length W, the largest tick + stay over its rows equals the longest stay of the log line;
  - the rows of one count that stay at least 18 ticks, moved on by 18 plain ticks, are exactly the rows of the next
    count (as sets).
Then it writes the distinct rows that stay at least MINSTAY ticks (default 36: two whole periods) to OUT, one per line:
width, stay, hexadecimal row.
"""
import re, sys
from scan import S, Sinv
PER = "SGGSGGSGGGSGGGSGGG"
TABLE = (((0, 0), (1, 1)), ((2, 1), (0, 0)), ((0, 1), (0, 0)))   # state, bit -> next state, output (as in Codex's scan)

def tick(x):
    q, y, i = 0, 0, 0
    while x or q:
        q, b = TABLE[q][x & 1]
        y |= b << i; x >>= 1; i += 1
    return y >> 1

def stay(x, limit=10000):
    t = 0
    while t < limit:
        y = tick(x); d = y.bit_length() - x.bit_length()
        if d != (1 if PER[t % 18] == "G" else -2):
            return t
        x = y; t += 1
    return t

def main():
    minstay = int(sys.argv[2]) if len(sys.argv) > 2 else 36
    out = sys.argv[3] if len(sys.argv) > 3 else None
    rows, longest = {}, {}
    for line in open(sys.argv[1]):
        if line.startswith("ROW "):
            _, W, t, cnt, bits = line.split()
            v = int(bits, 2); x = Sinv(v)
            assert S(x) == v
            rows.setdefault(int(W), {}).setdefault(int(t), set()).add(x)
        m = re.match(r"W +(\d+) .*longest stay (\d+)", line)
        if m:
            longest[int(m.group(1))] = int(m.group(2))
    bad_long, bad_next, keep, n = [], [], {}, 0
    for W, by in sorted(rows.items()):
        ts = sorted(by); best = 0
        for k, t in enumerate(ts):
            nxt = set()
            for x in by[t]:
                s = stay(x); n += 1
                best = max(best, t + s)
                if s >= 18:
                    y = x
                    for _ in range(18):
                        y = tick(y)
                    nxt.add(y)
                if s >= minstay:
                    keep[x] = max(keep.get(x, 0), s)
            if k + 1 < len(ts) and nxt != by[ts[k + 1]]:
                bad_next.append((W, t))
            if k + 1 == len(ts) and nxt:
                bad_next.append((W, t, "survivors after the last count"))
        if best + 1 != longest.get(W, best + 1):
            bad_long.append((W, best + 1, longest.get(W)))
    print(f"rows checked: {n}; lengths {min(rows)} to {max(rows)}")
    print(f"lengths where tick + stay of the best row differs from the longest stay of the log: {bad_long}")
    print(f"counts whose survivors after 18 plain ticks are not the next count's rows: {bad_next}")
    widths = sorted(x.bit_length() for x in keep)
    print(f"distinct rows staying at least {minstay} ticks from a period start: {len(keep)}, "
          f"widths {widths[0] if widths else '-'} to {widths[-1] if widths else '-'}")
    if out:
        with open(out, "w") as f:
            for x in sorted(keep, key=lambda x: (x.bit_length(), x)):
                f.write(f"{x.bit_length()} {keep[x]} {x:#x}\n")

if __name__ == "__main__":
    main()
