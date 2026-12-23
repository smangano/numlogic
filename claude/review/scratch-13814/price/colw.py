import sys
sys.path.insert(0, "/home/user/numlogic/claude/machines")
from show import dec, step
T = dec(13814, 3)
def columns(x, pmax):
    """Time word of every lab cell: letter at tick t = scanner state arriving at cell p at tick t (t <= p)."""
    n = x.bit_length()
    words = []
    w = "A"; 
    DU = {(0,'A'):('B',0),(0,'B'):('C',1),(0,'C'):('C',0),(1,'A'):('C',0),(1,'B'):('B',1),(1,'C'):('A',1)}
    for p in range(pmax):
        words.append(w)
        m = (x >> p) & 1
        out = []
        for ch in w:
            o, m = DU[(m, ch)]
            out.append(o)
        w = "".join(out) + "A"
    return words
if __name__ == "__main__":
    x = eval(sys.argv[1]); p0, p1, k = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    ws = columns(x, p1)
    prev = None
    for p in range(p0, p1):
        w = ws[p]; a = w.lstrip("C"); lead = len(w) - len(a)
        er = "" if prev is None else f"erosion {lead - prev}"
        prev = lead
        print(f"{p:4d} first tick {lead:4d} active {len(a):4d} {er:10s} {a[:k]}")
