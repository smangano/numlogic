import sys
sys.path.insert(0, "/home/user/numlogic/claude/machines")
sys.path.insert(0, "/home/user/numlogic/claude/review/checks")
from show import dec, step
T = dec(13814, 3)
F = lambda x: step(T, 3, x)
P, V, W = (29, 10, 23, 9, 20, 27), (23, 9, 21, 26, 29, 11), (15, 21, 27, 29, 11, 23)
END = (3, 5, 11, 13, 3, 3)
def peel(x):
    """(letters, phase, remainder) or None if the low five bits are not a P residue."""
    if x % 32 not in P: return None
    i = P.index(x % 32); u = x >> 5; w = ""
    while True:
        if u % 32 == V[i]: i, u, w = (i + 2) % 6, u >> 5, w + "V"
        elif u % 32 == W[i]: i, u, w = (i + 3) % 6, u >> 5, w + "W"
        else: break
    return w, i, u
if __name__ == "__main__":
    x = eval(sys.argv[1]); ticks = int(sys.argv[2])
    for t in range(ticks):
        r = peel(x)
        n = x.bit_length()
        if r is None: print(f"{t:3d} width {n:3d}  not locked  {format(x,'b')[::-1]}")
        else:
            w, i, u = r
            end = (u < 2 or u == END[i])
            print(f"{t:3d} width {n:3d} blocks {1+len(w):2d} remainder width {u.bit_length():3d} phase {i} {'ENDING' if end else ''} P{w} | {format(u,'b')[::-1] if u else ''}")
        x = F(x)
