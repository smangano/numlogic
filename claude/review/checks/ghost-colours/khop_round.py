# Test: with the count rounded up to the cycle level (congruent to r mod 4), is there always a later tick within k
# at which the rounded count is no larger?  Reports the largest wait needed and the number of failures at k.
# usage: khop_round.py START rule(hand|sat) r k src
import sys, collections
from ucore import T
start, rulename, r, k, src = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
def step(tape):
    """symbols: for 'hand': '1', '.', ':' (ever-one zero).  for 'sat': upper case = heavy (never filled), 'I','O' heavy one/zero, 'i','o' light."""
    q = start; out = []; i = 0; n = len(tape)
    while i < n or q != 'C':
        ch = tape[i] if i < n else ('.' if rulename == 'hand' else 'O')
        if rulename == 'hand':
            b = 1 if ch == '1' else 0
            q2, o = T[q, b]
            sym = '1' if o == 1 else (':' if q == 'A' else (':' if ch == ':' else '.'))
        else:
            b = 1 if ch in 'Ii' else 0; heavy = ch in 'IO'
            q2, o = T[q, b]
            if b == 0 and o == 1: heavy = False
            sym = ('I' if heavy else 'i') if o == 1 else ('O' if heavy else 'o')
        if i > 0: out.append(sym)
        q = q2; i += 1
    one = '1' if rulename == 'hand' else 'Ii'
    while out and out[-1] not in one: out.pop()
    return ''.join(out)
def pot(t):
    return len(t) + (t.count('.') if rulename == 'hand' else sum(1 for ch in t if ch in 'IO'))
def rnd(p): return p + ((r - p) % 4)
def seeds():
    if src.startswith('ex'):
        N = int(src[2:])
        for n in range(1, N + 1):
            for x in range(1 << (n-1), 1 << n): yield bin(x)[2:][::-1].replace('0', '.')
    else:
        stride = int(sys.argv[6]) if len(sys.argv) > 6 else 1
        for j, line in enumerate(open(src)):
            if j % stride == 0: yield line.strip()
maxwait = 0; fails = 0; tapes = 0; worst = None
for seed in seeds():
    t = seed if rulename == 'hand' else seed.replace('1', 'I').replace('.', 'O')
    orb = []; seen = {}
    while t not in seen:
        seen[t] = len(orb); orb.append(t); t = step(t)
    mu = seen[t]; L = len(orb); per = L - mu
    q = [rnd(pot(x)) for x in orb]
    ext = q + [q[mu + (j % per)] for j in range(k + per + 1)]
    for i in range(L):
        tapes += 1
        w = next((s for s in range(1, k + 1) if ext[i + s] <= q[i]), None)
        if w is None: fails += 1; worst = worst or (seed, orb[i])
        else: maxwait = max(maxwait, w)
print(f"start {start} rule {rulename} round to {r} mod 4, look-ahead {k}, {src}: {tapes} tapes, {fails} with no return within {k}, longest wait otherwise {maxwait}", ("first failure: %s at %s" % worst) if worst else "")
