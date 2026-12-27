"""Concrete check of the steering argument: a two-block reader at cut k follows Codex's 588-step Lean witness (seed 2 to 116 bits).
Rows are simulated in full; before each tick the low k bits are exchanged for a member of the SAME block, chosen by the steering rule."""
import os, re, sys, random
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'pairs')); sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from steer import system, steerable, effect, follows_all
from cols import column
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', '..', '..', 'lean', 'SmallMachine1494FreeWitness.lean')).read()
u = int(re.search(r"def choices : Nat :=\s*(0x[\da-f]+)", src)[1], 16); target = int(re.search(r"def target : Nat := (\d+)", src)[1])
T = [1494 // 6 ** j % 6 for j in range(6)]
def g(c, y):
    o = i = 0; q = c
    while y or q: e = T[2 * q + (y & 1)]; o |= (e & 1) << i; i += 1; q = e >> 1; y >>= 1
    return o >> 1
def F(x):
    o = q = i = 0
    while x or q: e = T[2 * q + (x & 1)]; o |= (e & 1) << i; i += 1; q = e >> 1; x >>= 1
    return o >> 1
ctrl = []; x = 2
for _ in range(588): u, b = divmod(u, 2); ctrl.append(b); x = F((x & ~1) | b)
assert u == 0 and x == target, "control word misread"
ctrl = [1] + ctrl                                         # from high part 0, one B step reaches high part 1 (= seed 2 one level up)
def run(k, blocks, names, nxt, label):
    idx = {w: i for i, w in enumerate(names)}; bid = {x: i for i, B in enumerate(blocks) for x in B}
    Hs = [0]
    for c in ctrl: Hs.append(g(c, Hs[-1]))
    nb = len(blocks); good = [set(range(nb))]                # backward: blocks from which the rest of the path can be followed
    for t in range(len(ctrl) - 1, -1, -1):
        c, h = ctrl[t], Hs[t] & 1
        good.append({i for i in range(nb) if any(effect(names[x][0], h) == c and bid[nxt[x, h ^ (names[x][0] != 'A')]] in good[-1] for x in blocks[i])})
    good.reverse(); assert good[0], "this path cannot be followed"
    members = {}
    for L in range(1 << k): members.setdefault(idx[column(L, k)], L)
    start = next(members[x] for x in blocks[min(good[0])]); row = start; mask = (1 << k) - 1; legal = True
    for t, c in enumerate(ctrl):
        H = row >> k; h = H & 1; cur = idx[column(row & mask, k)]
        opts = [x for x in blocks[bid[cur]] if effect(names[x][0], h) == c and bid[nxt[x, h ^ (names[x][0] != 'A')]] in good[t + 1]]
        legal &= bool(opts) and bid[opts[0]] == bid[cur]; row = F((row & ~mask) | members[opts[0]])
    print(f"{label}: cut {k}, blocks of {[len(b) for b in blocks]} classes, start {start}, {len(ctrl)} ticks, exchanges legal: {legal}, final width {row.bit_length()} (k + 115 = {k + 115}), high part equals the Lean target with its low bit dropped: {row >> k == target >> 1}")
random.seed(3)
for k in (7, 8, 10):
    names, nxt, _ = system(k); n = len(names)
    Aidx = [i for i in range(n) if names[i][0] == 'A']; run(k, [Aidx, [i for i in range(n) if i not in Aidx]], names, nxt, "entering state A or not")
    if k == 10: break
    while True:
        m = random.randrange(1, 2 ** (n - 1)); bl = [[x for x in range(n) if m >> x & 1], [x for x in range(n) if not m >> x & 1]]
        if follows_all(bl, names, nxt) and not steerable(bl, names, nxt): break
    run(k, bl, names, nxt, "random two-block reader")
