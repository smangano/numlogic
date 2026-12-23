import sys
sys.path.insert(0,"claude/machines")
from show import dec
def minimize(states, nx, ou):
    # states: list; nx[s][b], ou[s][b]; Mealy minimisation by partition refinement
    cls={s:(ou[s][0],ou[s][1]) for s in states}
    while True:
        new={s:(cls[s],cls[nx[s][0]],cls[nx[s][1]]) for s in states}
        ids={};
        for s in states: ids.setdefault(new[s],len(ids))
        new={s:ids[new[s]] for s in states}
        if len(set(new.values()))==len(set(cls.values())): return new
        cls=new
for code in (14247,13815,40374,1494,14031,13814,23649,17169):
    T=dec(code,3)
    # power automaton: start with single machine classes; compose minimized power with base
    st=list(range(3)); nx={q:(T[q,0][0],T[q,1][0]) for q in st}; ou={q:(T[q,0][1],T[q,1][1]) for q in st}
    c=minimize(st,nx,ou); sizes=[len(set(c.values()))]
    # quotient
    def quot(st,nx,ou,c):
        rep={}
        for s in st: rep.setdefault(c[s],s)
        S=list(rep); 
        return S,{k:(c[nx[rep[k]][0]],c[nx[rep[k]][1]]) for k in S},{k:ou[rep[k]] for k in S}
    S,NX,OU=quot(st,nx,ou,c)
    for k in range(2,11):
        # compose: first apply S-machine (power k-1) then base machine
        st2=[(s,q) for s in S for q in range(3)]
        nx2={};ou2={}
        for (s,q) in st2:
            r=[];o=[]
            for b in (0,1):
                b1=OU[s][b]; s1=NX[s][b]; q1,o1=T[q,b1]
                r.append((s1,q1)); o.append(o1)
            nx2[(s,q)]=tuple(r); ou2[(s,q)]=tuple(o)
        c=minimize(st2,nx2,ou2); S,NX,OU=quot(st2,nx2,ou2,c); sizes.append(len(S))
        if len(S)>60000: break
    print(code,sizes,flush=True)
