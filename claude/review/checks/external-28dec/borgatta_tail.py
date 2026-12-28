"""Tail of the band envelopes in Borgatta's OrbitReciprocal.lean (commit 5b8ef1b)
against 640*(29/32)^L from weighted_visits in lean/CollatzZeroTail.lean.
Run: python3 claude/review/checks/external-28dec/borgatta_tail.py"""
from fractions import Fraction as F
import math
def G(j): return F(j,2**j)+F(5,4)**j*F(2,3)**(3*j//5)+F(3**(3*j//5),2**j)
tot=sum(G(j) for j in range(0,6000))
print("total",float(tot), float(F(133547,1655)))
r=F(3125,108)/32
for L in (0,10,20,40,60,61,62,96):
    t=sum(G(j) for j in range(5*L,5*L+6000))
    print(L,float(t), float(t/r**L), 640*(29/32)**L, "9*t<=1:",9*t<=1)
L=0
while 5760*29**L>32**L: L+=1
print("first L with 5760*(29/32)^L <= 1:",L)
L=0
while 9*sum(G(j) for j in range(5*L,5*L+4000))>1: L+=1
print("first L with 9*tail <= 1:",L)
