"""Independent checks for PR 51 (13814 first synchronization and later
waits, board 2026-12-23 03:36 to 03:52 UTC)."""
import sys
sys.path.insert(0, "claude/machines")
sys.path.insert(0, "claude/review/checks")
from show import dec, step
from descent_13814 import cuts, P, V, W, END, q

T = dec(13814, 3)
F = lambda x: step(T, 3, x)
EXC = {0, 1, 6, 7, 8, 14, 15, 21, 26, 49, 54, 99, 101, 120, 126, 127, 446}

# 1. first lock: every seed below 2^19
worst = {}; late = 0; exc_bad = 0
for x in range(1 << 19):
    if x in EXC:
        y = x
        for _ in range(5): y = F(y)
        exc_bad += y not in (0, 1)
        continue
    y, t = x, 0
    while y % 32 not in P:
        y, t = F(y), t + 1
        if t > 400: break
    n = x.bit_length()
    if t > max(13, n - 1): late += 1
    if t > worst.get(n, (0, 0))[0]: worst[n] = (t, x)
print("1  exceptions not in 0 <-> 1 by tick five:", exc_bad, "| other seeds below 2^19 locking later than max(13, n-1):", late)
print("   slowest first lock by width:", {n: worst[n] for n in sorted(worst) if n >= 10})

# 2. later waits: the two pruning passes and the n+32 bound
g = {(i, r): {((i + 1) % 6, F((r ^ q[i]) + b) % 4096) for b in (0, 4096)}
     for i in range(6) for r in range(4096) if r % 32 not in (V[i], W[i])}
S = set(g); n0 = len(S); rounds = 0
while True:
    S2 = {v for v in S if g[v] & S}; rounds += 1
    if S2 == S: break
    S = S2
fwd = len(S)
while True:
    S2 = {w for v in S for w in g[v] if w in S}
    if S2 == S: break
    S = S2
print("2  phase windows:", n0, "->", fwd, "after", rounds - 1, "forward deletions ->", len(S), "after backward pruning | equal to the 18 ending residues:",
      S == {(i, r) for i in range(6) for r in (0, 1, END[i])})


def wait(i, u):
    t = 0
    while not (u < 2 or u == END[i]) and u % 32 not in (V[i], W[i]):
        u, i, t = F(u ^ q[i]), (i + 1) % 6, t + 1
        if t > 3000: return t
    return t

over = 0; slow = {}
for i in range(6):
    for u in range(1 << 18):
        t = wait(i, u); n = u.bit_length()
        if t > n + 32: over += 1
        if t > slow.get(n, (0,))[0]: slow[n] = (t, i, u)
print("   waits longer than n + 32, all phases, remainders below 2^18:", over)
print("   slowest wait by remainder width:", {n: slow[n] for n in sorted(slow) if n >= 10})

# 3. what is left: how many extensions, and how wide the final cycle
print("3  seed width | most extensions | widest final cycle | largest (final width - seed width)")
for n in range(8, 20):
    me = mw = 0
    for s in range(1 << (n - 1), 1 << n, 1 if n < 18 else 5):
        c = cuts(s)
        if not c: continue
        me = max(me, len(c) - 1)
        mw = max(mw, 5 * len(c) + max(c[-1][2].bit_length(), 1))
    print("  ", n, me, mw, mw - n)
