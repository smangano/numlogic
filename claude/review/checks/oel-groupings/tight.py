"""Is the constant in the pilot's bound 4 (w(F^t x) - w(x)) <= t + 9 (PR 119, verified/Proof001.lean) attained?
Run: python3 claude/review/checks/oel-groupings/tight.py"""
NX = [[0, 1], [2, 0], [0, 0]]; EM = [[0, 1], [1, 0], [1, 0]]
def F(x):
    q = 0; out = 0; j = 0
    while x >> j or q:
        b = (x >> j) & 1; out |= EM[q][b] << j; q = NX[q][b]; j += 1
    return out >> 1
best = -99; arg = None
for x in range(1 << 15):
    w = x.bit_length(); y = x
    for t in range(1, 81):
        y = F(y); v = 4 * (y.bit_length() - w) - t
        if v > best: best = v; arg = (x, t)
print("max of 4*(w(F^t x)-w(x)) - t over x < 2^15, t <= 80:", best, "at (x, t) =", arg)
