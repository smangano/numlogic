# share of ticks on which 2K+S does not change, on orbits of random 300-bit starts
import random
from ell import *
from collections import Counter
random.seed(1); c=Counter(); n=0
E=lambda x:(lambda L:2*len(L)+sum(L))(ell(x))
for _ in range(12):
    x=random.getrandbits(300)|1<<299; e=E(x)
    for t in range(500):
        x=F(x); f=E(x); c[f-e]+=1; e=f; n+=1
print("ticks",n,"share with 2K+S unchanged %.3f"%(c[0]/n)," other changes from",min(c),"to",max(c))
