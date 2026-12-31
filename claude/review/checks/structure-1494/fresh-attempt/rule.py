# closed form of G and F on past lists, checked against the integer map
from ell import *
import itertools, random
from fractions import Fraction
def norm(L):
    L=list(L)
    while L and L[-1]==0: L.pop()
    return L
def Gam(L):
    """list of G(x) from the list of x"""
    L=norm(L)
    i=0
    while i<len(L) and L[i]==0: i+=1
    if i==len(L): return []
    k=0
    while i+k<len(L) and L[i+k]==1: k+=1
    nxt=L[i+k] if i+k<len(L) else 0
    if nxt>=2:
        mid=[1,nxt-2] if k==0 else [2]+[1]*(k-1)+[0,nxt-2]
        return norm([0]*i+mid+L[i+k+1:])
    # pattern 1^k 0 : the tail gets three applications
    T=L[i+k+1:]
    for _ in range(3): T=Gam(T)
    T=T or [0]
    if k==1: return norm([0]*i+[3+T[0]]+T[1:])
    return norm([0]*i+[2]+[1]*(k-2)+[2+T[0]]+T[1:])
def drop(L):
    L=norm(L)
    if not L: return []
    if L[0]>=1: return norm([L[0]-1]+L[1:])
    return Gam(L[1:])
for x in range(1,60000):
    L=ell(x); assert Gam(L)==ell(G(x)); assert drop(L)==ell(x>>1); assert drop(Gam(L))==ell(F(x))
random.seed(3)
for _ in range(300):
    x=random.getrandbits(200)|1<<199
    assert drop(Gam(ell(x)))==ell(F(x))
print("closed rule on lists agrees with the machine: every x below 60000 and 300 random 200-bit rows")
