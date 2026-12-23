import sys
sys.path.insert(0, "/home/user/numlogic/claude/machines")
from show import dec, step
T = dec(13814, 3)
F = lambda x: step(T, 3, x)
x = eval(sys.argv[1]); t0, t1, k = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
for t in range(t1):
    if t >= t0:
        s = format(x, 'b')          # high bit first
        print(f"{t:4d} w={len(s):4d}  top-> {s[:k]}")
    x = F(x)
