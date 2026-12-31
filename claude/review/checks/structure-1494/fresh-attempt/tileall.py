# tiling group for any scanner table given by its census code (3 states unless stated)
import sys, itertools, subprocess
def dec(code,n):
    T={}
    for q in range(n):
        for b in range(2):
            v=code%(2*n); code//=2*n; T[q,b]=(v//2,v&1)
    return T
import tiles
def main():
    name=sys.argv[1];T=int(sys.argv[2]);J=int(sys.argv[3]);n=int(sys.argv[4]) if len(sys.argv)>4 else 3
    tiles.TAB[name]=dec(int(name),n)
    cmds='''Print("H1 = ",AbelianInvariants(G),"\\n");
P:=PresentationFpGroup(G,0);;SimplifyPresentation(P);;TzGoGo(P);;H:=FpGroupPresentation(P);;
Print("gens ",Length(GeneratorsOfGroup(H))," rels ",Length(RelatorsOfFpGroup(H)),"\\n");
if Length(RelatorsOfFpGroup(H))<6 then Print(RelatorsOfFpGroup(H),"\\n"); fi;
QUIT;'''
    s,v,e,r,c=tiles.gap(name,T,J,cmds)
    fn=f"/tmp/a{name}_{T}_{J}.g";open(fn,"w").write(s)
    p=subprocess.run(['timeout','60','gap','-q','-o','3g',fn],capture_output=True,text=True)
    print(f"[{name}] T={T} J={J}: V{v} E{e} F{r} comp{c} | "+p.stdout.strip()[-700:].replace('\n',' | '),flush=True)
main()
