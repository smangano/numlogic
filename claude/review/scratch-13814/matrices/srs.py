"""String rewriting form of the 13814 remainder system, and a check against the integer map.

A configuration is  L_i  w  $   with w a word over tape letters 0,1 and head letters A,B,C (low cell first).
  head rules   A0->0B  A1->0C  B0->1C  B1->1B  C0->0C  C1->1A
  end rules    A$->0B$  B$->1C$  C$->$
  tick rules   L_i b -> L_{i+1} delta(q_i,b)        (the lowest remainder cell is read in state q_i and leaves)
               L_i $ -> L_{i+1} delta(q_i,0) $
  lock rules   L_i <V_i> -> L_{i+2}     L_i <W_i> -> L_{i+3}
"""
import random, sys
sys.path.insert(0, "/home/user/numlogic/claude/machines")
from show import dec, step
T = dec(13814, 3)
P = (29, 10, 23, 9, 20, 27); V = (23, 9, 21, 26, 29, 11); W = (15, 21, 27, 29, 11, 23)
LONG = (3, 5, 11, 13, 3, 3); Q = (0, 1, 0, 1, 1, 1)
NX = {('A','0'):('B','0'), ('A','1'):('C','0'), ('B','0'):('C','1'), ('B','1'):('B','1'), ('C','0'):('C','0'), ('C','1'):('A','1')}
HEAD = [(s+b, o+n) for (s,b),(n,o) in NX.items()]            # e.g. 'A0' -> '0B'
END = [('A', '0B'), ('B', '1C'), ('C', '')]                   # before $
def bits5(d): return ''.join(str((d >> j) & 1) for j in range(5))
TICK = [(i, b, (i+1) % 6, NX[('AB'[Q[i]], b)][0]) for i in range(6) for b in '01']
TICK_EMPTY = [(i, (i+1) % 6, NX[('AB'[Q[i]], '0')][0]) for i in range(6)]
LOCK = [(i, bits5(V[i]), (i+2) % 6, 'V') for i in range(6)] + [(i, bits5(W[i]), (i+3) % 6, 'W') for i in range(6)]

def F(x): return step(T, 3, x)
def word(u): return ''.join(str((u >> j) & 1) for j in range(u.bit_length()))
def value(w):
    assert set(w) <= set('01'); return sum(1 << j for j, ch in enumerate(w) if ch == '1')

def finish(w):
    """Run every head to the end, rightmost first."""
    w = list(w)
    while True:
        idx = [k for k, ch in enumerate(w) if ch in 'ABC']
        if not idx: return ''.join(w)
        k = idx[-1]; s = w[k]
        if k + 1 == len(w):
            for l, r in END:
                if l == s: w[k:k+1] = list(r)
        else:
            n, o = NX[(s, w[k+1])]; w[k], w[k+1] = o, n

def tick_word(i, w):
    if w: return (i+1) % 6, finish(NX[('AB'[Q[i]], w[0])][0] + w[1:])
    return (i+1) % 6, finish(NX[('AB'[Q[i]], '0')][0])

if __name__ == "__main__":
    random.seed(1)
    # 1. tick rule = F(u xor Q[i]) and agrees with the full integer P_i + 32u
    for _ in range(4000):
        i = random.randrange(6); u = random.getrandbits(random.randrange(1, 40))
        j, w = tick_word(i, word(u))
        assert value(w) == F(u ^ Q[i]), (i, u)
        x = P[i] + 32 * u
        assert F(x) == P[j] + 32 * value(w), (i, u)
    # 2. lock rule: after removing V_i (W_i) the rest evolves on its own with phase i+2 (i+3)
    for _ in range(4000):
        i = random.randrange(6); u2 = random.getrandbits(random.randrange(1, 40))
        for row, sh in ((V, 2), (W, 3)):
            u = row[i] + 32 * u2
            a_i, a = i, u; b_i, b = (i + sh) % 6, u2
            for t in range(30):
                a_i, a = (a_i + 1) % 6, F(a ^ Q[a_i]); b_i, b = (b_i + 1) % 6, F(b ^ Q[b_i])
                assert a // 32 == b and a % 32 == row[a_i] and b_i == (a_i + sh) % 6, (i, u2, t)
    print("rules agree with the integer map on 4000 random ticks and 8000 random locks")
    print("HEAD", HEAD); print("TICK", TICK); print("TICK_EMPTY", TICK_EMPTY); print("LOCK", LOCK)
