# same as tiles.py, but every vertex also carries c = (distance to the previous one-bit) mod 3 = (time since the last flip) mod 3
import sys, itertools, subprocess
from tiles import TAB, run, colwords, sub
def build(T,J):
    tab=TAB['1494']
    # vertex data: (c at lower-left corner, window). c moves: right over bit b: 1 if b else c+1 ; up over state s: 1 if s else c+1 (s!=0 needs s==c)
    W=colwords(tab,T+1)
    E={};V={};rel=[]
    def v(x): return V.setdefault(x,len(V))
    def e(k,a,b):
        if k not in E: E[k]=(len(E),v(a),v(b))
        return E[k][0]
    n=0
    for c in range(3):
        for w in W:
            # column word must be compatible with c
            d=c;ok=True
            for s in w:
                if s:
                    if s!=d: ok=False;break
                    d=1
                else: d=(d+1)%3
            if not ok: continue
            for bt in itertools.product((0,1),repeat=J+1):
                q=run(tab,w,bt); n+=1
                st,bits=q
                cr=1 if bits[0][0] else (c+1)%3
                cu=1 if st[0][0] else (c+1)%3
                cc=1 if st[0][1] else (cr+1)%3
                cc2=1 if bits[1][0] else (cu+1)%3
                assert cc==cc2, (c,w,bt)
                if st[0][1]: assert st[0][1]==cr
                T1=T+1;J1=J+1
                v00=(c,sub(q,0,T,0,J));v01=(cr,sub(q,0,T,1,J1));v10=(cu,sub(q,1,T1,0,J));v11=(cc,sub(q,1,T1,1,J1))
                hb=e(('h',c,sub(q,0,T,0,J1)),v00,v01)
                ht=e(('h',cu,sub(q,1,T1,0,J1)),v10,v11)
                vl=e(('v',c,sub(q,0,T1,0,J)),v00,v10)
                vr=e(('v',cr,sub(q,0,T1,1,J1)),v01,v11)
                rel.append((hb,vr,ht,vl))
    return V,E,rel
def gap(V,E,rel,cmds):
    ends=[None]*len(E)
    for k,(i,a,b) in E.items(): ends[i]=(a,b,k)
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
    return s+"G:=F/r;;\n"+cmds, comps, tree, ends
CMDS='''Print("H1 = ",AbelianInvariants(G),"\\n");
P:=PresentationFpGroup(G,0);;SimplifyPresentation(P);;TzGoGo(P);;H:=FpGroupPresentation(P);;
Print("gens ",Length(GeneratorsOfGroup(H))," rels ",Length(RelatorsOfFpGroup(H)),"\\n");
if Length(RelatorsOfFpGroup(H))<12 then Print(RelatorsOfFpGroup(H),"\\n"); fi;
QUIT;'''
if __name__=='__main__':
    T=int(sys.argv[1]);J=int(sys.argv[2])
    V,E,rel=build(T,J)
    s,comps,tree,ends=gap(V,E,rel,CMDS)
    fn=f"/tmp/c1494_{T}_{J}.g"; open(fn,"w").write(s)
    p=subprocess.run(['timeout','100','gap','-q','-o','3g',fn],capture_output=True,text=True)
    print(f"with c: T={T} J={J}: vertices {len(V)} edges {len(E)} squares {len(rel)} components {comps}\n",p.stdout.strip()[-1200:],p.stderr[-300:],flush=True)
