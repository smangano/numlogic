"""Wire-history languages.  For wire i, the sequence over ticks of (state entering the wire, bit on the wire)
lies in a regular safety language L_i.  L_0 = all sequences with state 0.  L_{i+1} is computed from L_i:
state' = next(state, bit), and the bit b of wire i at the next tick equals out(state', bit of wire i+1 now).
If the L_i become periodic and, started above the input (first bit 0), the bits become 0 for ever after k wires,
then every orbit of an n-bit input stays below 2^(n+k)."""
import sys
import sys, os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
from ramp import dec
LAB=[(s,b) for s in range(3) for b in range(2)]
def canon(trans,init):
    # trans: dict state -> dict label -> state (deterministic), prune dead states, minimise, canonical numbering
    live=set(trans)
    while True:
        dead={q for q in live if not any(t in live for t in trans[q].values())}
        if not dead: break
        live-=dead
    if init not in live: return None
    tr={q:{a:t for a,t in trans[q].items() if t in live} for q in live}
    # reachable
    reach=[init];seen={init}
    for q in reach:
        for t in tr[q].values():
            if t not in seen: seen.add(t);reach.append(t)
    # minimise by partition refinement (all states accepting; signature = defined labels and classes)
    cls={q:0 for q in reach}
    while True:
        sig={q:(tuple(sorted((a,cls[t]) for a,t in tr[q].items()))) for q in reach}
        ids={};new={}
        for q in reach: new[q]=ids.setdefault(sig[q],len(ids))
        if len(ids)==len(set(cls.values())): cls=new;break
        cls=new
    # canonical numbering by BFS from init over sorted labels
    order={cls[init]:0};queue=[init];rep={cls[init]:init};out=[]
    i=0
    while i<len(queue):
        q=queue[i];i+=1;row=[]
        for a in LAB:
            if a in tr[q]:
                c=cls[tr[q][a]]
                if c not in order: order[c]=len(order);queue.append(tr[q][a])
                row.append((a,order[c]))
        out.append(tuple(row))
    return tuple(out)
def todict(c): return {i:{a:t for a,t in row} for i,row in enumerate(c)}
def step(T,c,first=None):
    D=todict(c)
    # NFA states (d, l, al): D-state d, pending label l of the lower wire, al = bits this wire may carry now
    def moves(d,l,al):
        res={}
        d2=D[d][l];s2=T[l[0],l[1]][0]
        for beta in al:
            o=T[s2,beta][1]
            up=T[s2,beta][0]
            al2=frozenset(T[up,x][1] for x in (0,1))
            for l2 in D[d2]:
                if l2[1]==o: res.setdefault((s2,beta),set()).add((d2,l2,al2))
        return res
    al0=frozenset((0,1)) if first is None else frozenset((first,))
    init=frozenset((0,l,al0) for l in D[0])
    trans={};todo=[init];seen={init}
    while todo:
        S=todo.pop();row={}
        for (d,l,al) in S:
            for m,tg in moves(d,l,al).items():
                row.setdefault(m,set()).update(tg)
        trans[S]={}
        for m,tg in row.items():
            fs=frozenset(tg);trans[S][m]=fs
            if fs not in seen: seen.add(fs);todo.append(fs)
    return canon(trans,init)
def bits_of(c):
    return {a[1] for row in c for a,_ in row}
def L0():
    return canon({0:{(0,0):0,(0,1):0}},0)
def run(code,maxw=40,maxk=12,verbose=False):
    T=dec(code);L=L0();seq=[L]
    while True:
        L=step(T,L)
        if L is None: return ('empty',len(seq))
        if L in seq: break
        seq.append(L)
        if len(seq)>maxw or len(L)>3000: return ('no period',len(seq),len(L))
    cyc=seq[seq.index(L):];worst=0
    for L in seq:
        Z=step(T,L,first=0);k=1
        while Z is not None and bits_of(Z)!={0}:
            Z=step(T,Z,first=0);k+=1
            if k>maxk: return ('no bound',len(seq),len(cyc),[len(x) for x in seq])
        worst=max(worst,k)
    return ('bound',worst,'wires',len(seq),'period',len(cyc),'sizes',[len(x) for x in seq])
if __name__=="__main__":
    for code in map(int,sys.argv[1:]): print(code,run(code),flush=True)
