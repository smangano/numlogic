"""Write the block automaton of a reader (rate.py format) for restricted.cpp: m, then for block i and letter 2c+h the mask of next blocks.
Also the subset automaton: number of reachable subsets, whether the empty set is reachable, and growth rate of followable words."""
import sys
import os; S=os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
sys.path.insert(0,S+'/pairs'); sys.path.insert(0,S+'/steer')
from steer import system, effect
from cols import column
def nfa(k, f):
    names,nxt,_=system(k); idx={w:i for i,w in enumerate(names)}
    t=open(f).read().split(); rate=float(t[0]); trip=list(map(int,t[2:])); B={}
    for i in range(0,len(trip),3): B.setdefault(trip[i+1],set()).add(idx[column(trip[i],k)])
    bl=[sorted(B[b]) for b in sorted(B)]; bid={x:i for i,b in enumerate(bl) for x in b}; m=len(bl)
    tab=[[0]*4 for _ in range(m)]
    for i,b in enumerate(bl):
        for c in (0,1):
            for h in (0,1):
                for x in b:
                    q=names[x][0]
                    if effect(q,h)==c: tab[i][2*c+h]|=1<<bid[nxt[x,h^(q!='A')]]
    return rate,m,tab
if __name__=='__main__':
    k=int(sys.argv[1])
    for m in map(int,sys.argv[2:]):
        rate,mm,tab=nfa(k,f'part_{k}_{m}.txt')
        open(f'nfa_{k}_{m}.txt','w').write(f"{mm}\n"+'\n'.join(' '.join(map(str,r)) for r in tab)+'\n')
        start=(1<<mm)-1; seen={start:0}; todo=[start]; E=[]; dead=False; cap=60000
        while todo and len(seen)<cap:
            s=todo.pop()
            for l in range(4):
                s2=0
                for i in range(mm):
                    if s>>i&1: s2|=tab[i][l]
                if not s2: dead=True; continue
                if s2 not in seen: seen[s2]=len(seen); todo.append(s2)
                E.append((seen[s],seen[s2]))
        n=len(seen); v=[1.0]*n; lam=0
        if not todo:
            for it in range(300):
                w=[0.0]*n
                for a,b in E: w[a]+=v[b]
                lam=max(w) or 1; v=[x/lam for x in w]
        print(f"cut {k}, {mm} states, adds {rate:.4f}: subsets {n}{'+' if todo else ''}, some word not followable: {dead}, followable words grow by {lam:.4f} per tick (4 = all)",flush=True)
