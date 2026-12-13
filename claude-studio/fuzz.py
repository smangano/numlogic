import autorank as A, random, sys
from ortools.sat.python import cp_model
random.seed(int(sys.argv[1])); n=3; agree=[0,0]; bad=0
s=cp_model.CpSolver(); s.parameters.num_workers=1
for it in range(int(sys.argv[2])):
    system=random.choice(["ONLY0","ONLY1","ALT","AP","NO11"])
    K=2;KC=3
    t={x:[random.choice([0,1,2,3,3]) for j in range(n)] for x in "ab"}
    w={x:[random.randint(0,K) for j in range(n)] for x in "ab"}
    kap=[random.randint(0,KC) for j in range(n)]
    marks=sorted({r[1] for r in A.SYSTEMS[system]}|{r[2] for r in A.SYSTEMS[system]})
    start={mk:(0 if i==0 else random.randrange(n)) for i,mk in enumerate(marks)}
    strict=[random.randint(0,1) for _ in A.SYSTEMS[system]]
    sol=dict(n=n,t=t,w=w,kap=kap,start=start,strict=strict)
    viol=A.test(system,sol,3000)
    m,v=A.build(system,n,K,KC,"none" if False else "all",symmetry=False) if False else A.build(system,n,K,KC,"0",symmetry=False)
    # override strict flags exactly
    for b,sv in zip(v["stricts"],strict): pass
    for x in "ab":
        for j in range(n):
            m.Add(v["Tb"][x][j][t[x][j]]==1); m.Add(v["wt"][x][j]==w[x][j])
    for j in range(n): m.Add(v["kap"][j]==kap[j])
    for mk in marks: m.Add(v["St"][mk][start[mk]]==1)
    ok=True
    if strict[0]==0: continue        # mode "0" forces rule 0 strict; skip others
    for b,sv in zip(v["stricts"][1:],strict[1:]): m.Add(b==sv)
    feas=s.Solve(m) in (cp_model.OPTIMAL,cp_model.FEASIBLE)
    if feas==(viol is None): agree[feas]+=1
    else: bad+=1; print("MISMATCH",system,sol,viol,feas)
print("agree infeasible/feasible:",agree,"mismatch:",bad)
