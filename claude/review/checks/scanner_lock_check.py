"""Check the lock system of a scanner against its integer map.

Follows x under F and, beside it, a stack of locked blocks plus a remainder under the phase ticks,
taking every lock as soon as it applies.  At every tick the stack and remainder must spell F^t(x).
Also reports how many remainders (as words with their zeros kept) run down to the empty word.
Usage (repository root): python3 claude/review/checks/scanner_lock_check.py CODE [bits] [samples]
"""
import sys, random
sys.path.insert(0, "claude/review/checks"); sys.path.insert(0, "claude/machines")
from show import step
from arctic_sat_scanner import system
from scanner_locks import quiet_set, block_tick

code = int(sys.argv[1]); bits = int(sys.argv[2]) if len(sys.argv) > 2 else 40; N = int(sys.argv[3]) if len(sys.argv) > 3 else 2000
S = system(code); T = S['T']; quiet = quiet_set(T, 3); ph = S['phases']
nxt = {i: j for i, b, j, s in S['TICK'] if b == '0'}
def tick_word(i, w):
    q = ph[i][0]; out = []
    for ch in w:
        q, o = T[q, int(ch)]; out.append(o)
    while q not in quiet:
        q, o = T[q, 0]; out.append(o)
    return nxt[i], ''.join(map(str, out[1:]))
def spell(blocks, w):
    s = ''.join(format(p, f'0{k}b')[::-1] for p, k, i in blocks) + w
    return sum(1 << j for j, ch in enumerate(s) if ch == '1')
random.seed(7); nticks = 0; nlocks = 0; emptied = 0; worst = 0
for trial in range(N):
    n = random.randrange(1, bits + 1); x = random.getrandbits(n)
    w = ''.join(str((x >> j) & 1) for j in range(n)); i = 0; blocks = []; done = None
    for t in range(3 * n + 40):
        fired = True
        while fired:
            fired = False
            for (pi, lw, pj, lab) in S['LOCK']:
                if pi == i and w.startswith(lw):
                    blocks.append((sum(1 << j for j, ch in enumerate(lw) if ch == '1'), len(lw), i)); w = w[len(lw):]; i = pj; fired = True; nlocks += 1; break
        assert spell(blocks, w) == x, (code, trial, t)
        if w == '' and done is None: done = t
        # one tick: every block from the bottom up, each at the phase it was locked under, then the remainder
        nb = []
        for p, k, bi in blocks:
            r = block_tick(T, ph[bi][0], p, k); assert r is not None
            nb.append((r[0], k, nxt[bi]))
        blocks = nb; i, w = tick_word(i, w); x = step(T, 3, x); nticks += 1
    if done is not None: emptied += 1; worst = max(worst, done - n)
print(f"{code}: {N} random starts up to {bits} bits, {nticks} ticks, {nlocks} locks, decomposition always spells F^t(x)")
print(f"   remainder word reached empty in {emptied} of {N} runs; latest at tick length+{worst}")
