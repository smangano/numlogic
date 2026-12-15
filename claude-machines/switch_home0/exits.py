"""exits.py - a path to residue 0 from each cycle of the keep-F-at-0 rule, inside F <= cap.

By census.py every F = 0 state runs into one of these cycles without leaving F = 0.  So "every F = 0 state reaches 0
inside F <= 2" holds at width k exactly when each cycle other than {0} has such an exit.  This script finds a
shortest exit from the least element of each cycle by breadth-first search with exact replay, for cap 1 and cap 2.

  python3 -B exits.py KMIN KMAX [LIMIT]     LIMIT = most states to visit per search (default 600000)
"""
import sys
from collections import deque
from census import cycles

def T(x): return x // 2 if x % 2 == 0 else (3 * x + 1) // 2

def F(x, k):
    Q = 1 << k; r = k // 2; p = k % 2
    f = p * int(x % 2 == 1 and 3 * x + 1 >= 2 * Q); t = x
    for j in range(2 * r):
        if j % 2 == p: f += t % 2
        t = T(t)
    return f

def step(L, a, Q):
    if a == 0 and L % 2 == 1 and 3 * L + 1 >= 2 * Q: return None
    return T((T(L) + a * (Q // 2)) % Q) % Q

def exit_path(k, src, cap, limit):
    Q = 1 << k; par = {src: None}; dq = deque([src])
    while dq:
        x = dq.popleft()
        if x == 0:
            w = ""
            while par[x] is not None: x, a = par[x]; w = str(a) + w
            return w
        for a in (0, 1):
            y = step(x, a, Q)
            if y is None or y in par or F(y, k) > cap: continue
            par[y] = (x, a); dq.append(y)
        if len(par) > limit: return "?"
    return None

if __name__ == "__main__":
    limit = int(sys.argv[3]) if len(sys.argv) > 3 else 600000
    for k in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
        X, idx, cs = cycles(k)
        for length, least, basin, members in sorted(cs, key=lambda c: c[1]):
            if least == 0: continue
            w1 = exit_path(k, least, 1, limit); w2 = w1 if w1 not in (None, "?") else exit_path(k, least, 2, limit)
            cap = 1 if w1 not in (None, "?") else 2
            note = "" if w1 != "?" else " (cap 1 undecided within the limit)"
            print("k=%d cycle of %d through %d, basin %d: cap %d, %s pairs %s%s" % (k, length, least, basin, cap, len(w2) if w2 not in (None, "?") else "-", w2, note), flush=True)
