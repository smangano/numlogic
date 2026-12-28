import sys
import os; S=os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
sys.path.insert(0,S+'/pairs'); sys.path.insert(0,S+'/steer')
from steer import system, effect, follows_all
for k in (1,2,4,6,8,10):
    names,nxt,_=system(k); n=len(names)
    for nm,key in (('BvsAC',lambda w:w[0]=='B'),('CvsAB',lambda w:w[0]=='C'),('AvsBC',lambda w:w[0]=='A')):
        bl=[[i for i in range(n) if key(names[i])],[i for i in range(n) if not key(names[i])]]
        if not all(bl): continue
        bid={x:i for i,b in enumerate(bl) for x in b}; tab=[[0]*4 for _ in bl]
        for i,b in enumerate(bl):
            for c in (0,1):
                for h in (0,1):
                    for x in b:
                        q=names[x][0]
                        if effect(q,h)==c: tab[i][2*c+h]|=1<<bid[nxt[x,h^(q!='A')]]
        open(f'c_{k}_{nm}.txt','w').write("2\n"+'\n'.join(' '.join(map(str,r)) for r in tab)+'\n')
        # Codex's word: 0 ->B 1 ->B 0 ->B 1 : letters (c=1,h=0),(1,1),(1,0)
        S0={0,1}
        for c,h in ((1,0),(1,1),(1,0)):
            S0={j for i in S0 for j in range(2) if tab[i][2*c+h]>>j&1}
        print(f"cut {k} {nm}: copies every path {follows_all(bl,names,nxt)}, follows 0->1->0->1: {bool(S0)}",flush=True)
