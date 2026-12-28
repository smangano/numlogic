"""Independent checks of PR 111 (scanner 11286), written from the table in notes/11286-escape.md, not from Codex's code."""
import sys, itertools
T = {0: [(0,0),(1,1)], 1: [(0,1),(2,0)], 2: [(1,0),(0,1)]}
def scan(x):
    q = 0; out = []; D = 0; i = 0; states = []
    while x >> i or q:
        b = (x >> i) & 1
        if q == 2 and (x >> (i+1)) & 1: D += 1
        q2, e = T[q][b]; out.append(e); q = q2; i += 1
    return out, D
def F(x):
    out, _ = scan(x); return sum(e << k for k, e in enumerate(out[1:]))
def Dc(x): return scan(x)[1]
def R(x):   # same transitions; copy the bit in A and B, flip it in C; nothing dropped
    q = 0; y = 0; i = 0
    while x >> i or q:
        b = (x >> i) & 1; y |= (b ^ (q == 2)) << i; q = T[q][b][0]; i += 1
    return y
gray = lambda z: z ^ (z >> 1)
