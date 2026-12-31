"""Checks of the worked examples in D223-RESEARCH-NOTE.md (PR 168). Finite boxes, plus the hand arguments noted below."""
from itertools import product
from math import comb
T0 = lambda L, R: (L+2, R+2)
T1 = lambda L, R: (0, -1) if L == 1 or R-L == 1 else (L, R+3)
box = list(product(range(-40, 41), repeat=2))
def inductive(I): return I(0, 0) and all(I(*T(*s)) for s in box if I(*s) for T in (T0, T1))
goal = lambda L, R: L <= R
P = lambda L, R: L % 2 == 0
Q = lambda L, R: (R-L) % 3 == 0
print("B, note's invariant goal+P+Q:", inductive(lambda *s: goal(*s) and P(*s) and Q(*s)))
print("B, without P:", inductive(lambda *s: goal(*s) and Q(*s)), " without Q:", inductive(lambda *s: goal(*s) and P(*s)))
S = lambda L, R: L >= 0 and L != 1 and R-L >= 0 and R-L != 1
print("B, no congruence at all (L >= 0, L != 1, R-L >= 0, R-L != 1):", inductive(S), " implies the goal:", all(goal(*s) for s in box if S(*s)))
M1 = lambda L, R: goal(*(L, R)) and Q(L, R) and L >= 0 and L != 1
print("B, Q without P but with L >= 0, L != 1:", inductive(M1))
G = lambda x, y: (2*x+1, max(2*x+1, x+y))
def t(x, y):
    n = 0
    while x != y: x, y = G(x, y); n += 1
    return n
print("C, entry time equals y-x for 0 <= x <= y < 40:", all(t(x, y) == y-x for y in range(40) for x in range(y+1)))
print("A, g >= 1 kept by a*g-1, a*g+1 for a = 2..9:", all(a*g-1 >= 1 for a in range(2, 10) for g in range(1, 100)))
sign = lambda p: sum(comb(8, k)*p**k*(1-p)**(8-k) for k in (7, 8))
print("sign test, 7 of 8, no ties: chance under the null %.3f;" % sign(.5), "power if memory truly wins 70%% / 80%% / 90%% of families: %.2f / %.2f / %.2f" % (sign(.7), sign(.8), sign(.9)))
