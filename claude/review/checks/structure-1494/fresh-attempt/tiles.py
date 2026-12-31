# Fundamental group of the complex of T x J windows of the space-time diagram of a scanner.
# vertex = T x J window, horizontal edge = T x (J+1), vertical edge = (T+1) x J, square = (T+1) x (J+1).
import sys, itertools
TAB={ # state,bit -> (next,emit)
 '1494':{(0,0):(0,0),(0,1):(1,1),(1,0):(2,1),(1,1):(0,0),(2,0):(0,1),(2,1):(0,0)},
 'collatz3':{(0,0):(0,0),(0,1):(1,1),(1,0):(0,1),(1,1):(2,0),(2,0):(1,0),(2,1):(2,1)}, # control: carry machine of 3x+c
 'gray':{(0,0):(0,0),(0,1):(1,1),(1,0):(0,1),(1,1):(1,0)}, # control: x xor (x<<1)
}
def run(tab,left,bottom):
    """left: tuple of T states (time order), bottom: tuple of J bits. returns full labelled window"""
    b=list(bottom); st=[]; bits=[tuple(b)]
    for s in left:
        row=[s]
        for j in range(len(b)):
            s,b[j]=tab[s,b[j]]
            row.append(s)
        st.append(tuple(row)); bits.append(tuple(b))
    return (tuple(st),tuple(bits))
def colwords(tab,T,depth=14):
    n=1+max(s for s,_ in tab)
    cur=set(itertools.product(range(n),repeat=T))
    for d in range(depth):
        new=set()
        for w in cur:
            for x in (0,1):
                b=x;out=[]
                for s in w:
                    q,b=tab[s,b]; out.append(q)
                new.add(tuple(out))
        if new==cur: break
        cur=new
    return cur
def sub(win,t0,t1,j0,j1):
    st,bits=win
    return (tuple(r[j0:j1+1] for r in st[t0:t1]),tuple(r[j0:j1] for r in bits[t0:t1+1]))
def build(name,T,J):
    tab=TAB[name]
    W=colwords(tab,T+1)
    sq=[]
    for w in W:
        for bt in itertools.product((0,1),repeat=J+1):
            sq.append(run(tab,w,bt))
    E={};V={}
    rel=[]
    def v(x): return V.setdefault(x,len(V))
    def e(kind,x,a,b):
        k=(kind,x)
        if k not in E: E[k]=(len(E),v(a),v(b))
        return E[k][0]
    for q in sq:
        T1=T+1;J1=J+1
        v00=sub(q,0,T,0,J);v01=sub(q,0,T,1,J1);v10=sub(q,1,T1,0,J);v11=sub(q,1,T1,1,J1)
        hb=e('h',sub(q,0,T,0,J1),v00,v01)
        ht=e('h',sub(q,1,T1,0,J1),v10,v11)
        vl=e('v',sub(q,0,T1,0,J),v00,v10)
        vr=e('v',sub(q,0,T1,1,J1),v01,v11)
        rel.append((hb,vr,ht,vl)) # hb*vr = vl*ht
    return V,E,rel
def gap(name,T,J,cmds):
    V,E,rel=build(name,T,J)
    ends=[None]*len(E)
    for k,(i,a,b) in E.items(): ends[i]=(a,b,k)
    # spanning forest
    par=list(range(len(V)))
    def f(x):
        while par[x]!=x: par[x]=par[par[x]]; x=par[x]
        return x
    tree=set()
    for i,(a,b,k) in enumerate(ends):
        ra,rb=f(a),f(b)
        if ra!=rb: par[ra]=rb; tree.add(i)
    comps=len({f(x) for x in range(len(V))})
    s=f"F:=FreeGroup({len(E)});;g:=GeneratorsOfGroup(F);;\nr:=[];;\n"
    for i in tree: s+=f"Add(r,g[{i+1}]);\n"
    for hb,vr,ht,vl in rel: s+=f"Add(r,g[{hb+1}]*g[{vr+1}]*(g[{vl+1}]*g[{ht+1}])^-1);\n"
    s+="G:=F/r;;\n"+cmds
    return s,len(V),len(E),len(rel),comps
if __name__=='__main__':
    import subprocess
    name=sys.argv[1];T=int(sys.argv[2]);J=int(sys.argv[3])
    cmds='''Print("H1 = ",AbelianInvariants(G),"\\n");
P:=PresentationFpGroup(G,0);;SimplifyPresentation(P);;TzGoGo(P);;H:=FpGroupPresentation(P);;
Print("gens ",Length(GeneratorsOfGroup(H))," rels ",Length(RelatorsOfFpGroup(H)),"\\n");
if Length(RelatorsOfFpGroup(H))<12 then Print(RelatorsOfFpGroup(H),"\\n"); fi;
QUIT;'''
    s,v,e,r,c=gap(name,T,J,cmds)
    print(f"{name} T={T} J={J}: vertices {v} edges {e} squares {r} components {c}",flush=True)
    open(f"/tmp/{name}_{T}_{J}.g","w").write(s)
    p=subprocess.run(['timeout','100','gap','-q','-o','3g',f"/tmp/{name}_{T}_{J}.g"],capture_output=True,text=True)
    print(p.stdout.strip()[-1500:],p.stderr[-300:])
