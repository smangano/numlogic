"""Random and one-sided two-block readers at cut k (blocks are unions of column classes), written in beamblock's file format."""
import os, sys, random
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'pairs'))
from cols import classes, column
for k in (6,7,8,9,10):
    cl=sorted(classes(k).values(),key=len,reverse=True); n=len(cl); random.seed(k); J=[]
    for t in range(4): J.append(('r%d'%t,[random.randrange(2) for _ in cl]))
    J.append(('top',[int(i>0) for i in range(n)]))                       # heaviest class alone
    J.append(('A',[int(column(c[0],k)[0]!='A') for c in cl]))  # by the entering state only: A or not
    for name,l in J:
        f=0; w=[len(c)/2**k for c in cl]; f=sum(w[i]*(l.count(l[i])-1) for i in range(n)); cnt=[0,0]; o=[]
        for c,b in zip(cl,l): o+= [f"{L} {b} {cnt[b]}" for L in c]; cnt[b]+=1
        open(f'two_{k}_{name}.txt','w').write(f"{f:.5f} 2 "+' '.join(o)+'\n')
