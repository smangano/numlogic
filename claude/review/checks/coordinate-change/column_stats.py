"""How many words the column step merges, and how repetitive column words are on a real orbit.  About 1 min."""
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "machines"))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from column_words import *
import itertools
# lossiness
for n in range(1,13):
    ims=set(); 
    for w in itertools.product((0,1,2),repeat=n-1):
        for f in (1,2):
            ims.add(dstep((f,)+w))
    print(n, 2*3**(n-1), len(ims))
import collections, math
import random, collections, math
random.seed(7)
def strip(W):
    i=0
    while i<len(W) and W[i]==0: i+=1
    return W[i:]
x=random.getrandbits(1500)|(1<<1499)
U=strip(col(x))
print("len after input",len(U))
facs={k:collections.Counter() for k in (4,6,8,10,12)}
lens=[]
for t in range(3000):
    U=dstep(U); lens.append(len(U))
    if t>=300 and t%5==0:
        s=show(U)
        for k in facs:
            for i in range(len(s)-k+1): facs[k][s[i:i+k]]+=1
print("lens",lens[::300])
for k,c in facs.items():
    n=sum(c.values()); H=-sum(v/n*math.log2(v/n) for v in c.values())
    print(k,"distinct",len(c),"of",3**k,"entropy bits",round(H,2),"per letter",round(H/k,3))
# also the input-driven word right after input
s=show(strip(col(x)))
c=collections.Counter(s[i:i+8] for i in range(len(s)-7)); print("right after input: distinct 8-factors",len(c))
print(facs[4].most_common(40))
