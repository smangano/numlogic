# Alexander ideal of the tiling group: G'/G'' = Z[s^+-1,t^+-1]/J when G has two generators and H1 = Z^2.
import sys, subprocess, re
import tiles
from sympy import symbols, groebner, Poly, expand, cancel, together, factor_list, GF, QQ
s,t,S,T_=symbols('s t S T')
def dec(code,n):
    T={}
    for q in range(n):
        for b in range(2):
            v=code%(2*n); code//=2*n; T[q,b]=(v//2,v&1)
    return T
name=sys.argv[1];T=int(sys.argv[2]);J=int(sys.argv[3])
if name.isdigit(): tiles.TAB[name]=dec(int(name),3)
cmds='''P:=PresentationFpGroup(G,0);;TzOptions(P).printLevel:=0;;SimplifyPresentation(P);;TzGoGo(P);;TzGoGo(P);;H:=FpGroupPresentation(P);;
Print("N ",Length(GeneratorsOfGroup(H)),"\\n");
for r in RelatorsOfFpGroup(H) do Print("R ",TietzeWordAbstractWord(r,GeneratorsOfGroup(FreeGroupOfFpGroup(H))),"\\n"); od;
QUIT;'''
src,v,e,r,c=tiles.gap(name,T,J,cmds)
fn=f"/tmp/al{name}_{T}_{J}.g";open(fn,"w").write(src)
p=subprocess.run(['timeout','50','gap','-q','-o','3g',fn],capture_output=True,text=True)
out=p.stdout.replace('\\\n','')
n=int(re.search(r'N (\d+)',out).group(1))
rels=[]
for m in re.finditer(r'R \[(.*?)\]',out,re.S):
    rels.append([int(x) for x in m.group(1).replace('\n',' ').split(',')])
if n!=2: print(f"[{name}] T={T} J={J}: {n} generators, {len(rels)} relators: skipped",flush=True); sys.exit()
# Fox derivative wrt generator 1, in Laurent polynomials as dict (i,j)->coef ; must equal p*(t-1)
ps=[]
for w in rels:
    i=j=0; d={}
    for x in w:
        if x==1: d[i,j]=d.get((i,j),0)+1; i+=1
        elif x==-1: i-=1; d[i,j]=d.get((i,j),0)-1
        elif x==2: j+=1
        elif x==-2: j-=1
    assert i==0 and j==0,(i,j)
    d={k:c for k,c in d.items() if c}
    if not d: ps.append(0); continue
    mi=min(k[0] for k in d); mj=min(k[1] for k in d)
    poly=sum(c*s**(k[0]-mi)*t**(k[1]-mj) for k,c in d.items())
    q,rem=Poly(poly,s,t).div(Poly(t-1,s,t)); assert rem.is_zero
    ps.append(q.as_expr())
line=f"[{name}] T={T} J={J}: "+"; ".join(str(factor_list(q)[0])+'*'+'*'.join(f'({a})^{b}' for a,b in factor_list(q)[1]) if q!=0 else '0' for q in ps)[:420]
res=[]
for dom,lab in ((QQ,'Q'),(GF(2),'F2'),(GF(3),'F3'),(GF(5),'F5'),(GF(7),'F7')):
    gens=[q for q in ps if q!=0]+[s*S-1,t*T_-1]
    try:
        if lab=='Q': g=groebner(gens,S,T_,s,t,order='lex',domain=QQ)
        else: g=groebner(gens,S,T_,s,t,order='lex',modulus=int(lab[1:]))
        ex=[str(a) for a in g.exprs]
        res.append(f"{lab}: "+("trivial" if ex==['1'] else ', '.join(ex)[:200]))
    except Exception as er: res.append(f"{lab}: err {er}")
print(line+"\n    "+"\n    ".join(res),flush=True)
