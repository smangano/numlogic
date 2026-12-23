import sys
sys.path.insert(0, "/home/user/numlogic/claude/machines")
from show import dec, step
T = dec(13814, 3)
def lab(x, ticks, width=None):
    """Print the orbit in the lab frame: row t is shifted right by t; each cell shows the bit,
    upper-case state letters are printed underneath when asked."""
    rows = []
    for t in range(ticks):
        bits = []; states = []
        q = 0; i = 0
        while x >> i:
            b = (x >> i) & 1
            states.append("ABC"[q]); bits.append(b)
            q = T[q, b][0]; i += 1
        rows.append((t, bits, states))
        x = step(T, 3, x)
        if x < 2: break
    for t, bits, states in rows:
        line = " " * t + "".join(".#"[b] if s == "C" else ("ab"[s == "B"] if b == 0 else "AB"[s == "B"]) for b, s in zip(bits, states))
        print(f"{t:3d} {len(bits):3d} {line}")
if __name__ == "__main__":
    x = eval(sys.argv[1]); lab(x, int(sys.argv[2]))
