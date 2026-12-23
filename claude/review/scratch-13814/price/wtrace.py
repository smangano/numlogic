import sys
sys.path.insert(0, "/home/user/numlogic/claude/machines")
from show import dec, step
from rem import peel, END
T = dec(13814, 3); F = lambda x: step(T, 3, x)
x = eval(sys.argv[1]); cap = int(sys.argv[2]); every = int(sys.argv[3])
prev = None; t = 0; out = []
w0 = x.bit_length()
runs = []   # maximal stretches of consecutive +1 ticks
cur = 0; start = 0
while t < cap:
    r = peel(x)
    w = x.bit_length()
    if r is not None:
        ws, i, u = r
        rem = u.bit_length(); blocks = 1 + len(ws)
        if u < 2 or u == END[i]:
            print(f"ending at tick {t}: width {w}, blocks {blocks}"); break
    else:
        rem = -1; blocks = 0
    if t % every == 0: print(f"t={t:5d} width {w:5d} ({w-w0:+5d}) blocks {blocks:4d} remainder {rem:5d}  top-> {format(x,'b')[:60]}")
    y = F(x)
    d = y.bit_length() - w
    if d == 1:
        if cur == 0: start = t
        cur += 1
    else:
        if cur >= 6: runs.append((start, cur))
        cur = 0
    x = y; t += 1
print("stretches of 6 or more consecutive +1 ticks (start, length):", runs)
