"""Column view of 13814: the word of scanner states seen by one tape cell over time."""
import sys
DU = {(0, 'A'): ('B', 0), (0, 'B'): ('C', 1), (0, 'C'): ('C', 0),
      (1, 'A'): ('C', 0), (1, 'B'): ('B', 1), (1, 'C'): ('A', 1)}
def col(sig, c):
    out = []
    for s in sig:
        o, c = DU[c, s]
        out.append(o)
    return "".join(out) + "A"
def columns(x, pmax):
    sig = "A"; res = [sig]
    for p in range(pmax):
        sig = col(sig, (x >> p) & 1); res.append(sig)
    return res
if __name__ == "__main__":
    x = eval(sys.argv[1]); pmax = int(sys.argv[2])
    n = x.bit_length()
    for p, s in enumerate(columns(x, pmax)):
        if p >= n - 2:
            a = s.lstrip("C")
            print(f"{p:3d} {len(a):3d} {' ' * (len(s) - len(a))}{a.replace('C', '.')}")
