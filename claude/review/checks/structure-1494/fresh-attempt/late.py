# are late rows of an orbit like fair random past words? length per bit, share of ones in the word
import sys
from ell import *
import random
random.seed(7)
def st(x):
    L=ell(x); return len(L),sum(L),x.bit_length()
def rnd(N):   # number whose past word is N fair symbols, last one 1
    y=1
    for _ in range(N-1): y=2*y+1 if random.random()<.5 else 2*G(y)
    return y
for lab,mk,T in (("random 400-bit starts, tick 0",lambda:random.getrandbits(400)|1<<399,0),("same, tick 800",lambda:random.getrandbits(400)|1<<399,800),("fair random past words of 430 symbols",lambda:rnd(430),0),("same, tick 400",lambda:rnd(430),400)):
    k=s=w=0
    for _ in range(60):
        x=mk()
        for t in range(T): x=F(x)
        a,b,c=st(x);k+=a;s+=b;w+=c
    print(f"{lab}: K/width {k/w:.3f}  ones in the word {s/(k+s):.3f}  symbols/width {(k+s)/w:.3f}  mean width {w/60:.0f}")
