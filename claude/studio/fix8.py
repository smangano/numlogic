import autorank as A, time
from ortools.sat.python import cp_model
C=[8,4,2,1,9,13,15,16]; pos={c:i for i,c in enumerate(C)}; n=8
val=lambda x:(x&-x).bit_length()-1
t={"a":[],"b":[]}; w={"a":[],"b":[]}
for c in C:
    for b,x in enumerate("ab"):
        k,r=divmod(c+17*b,2)
        t[x].append(pos[k] if r==0 else n); w[x].append(int(r==0))
sol=dict(n=n,t=t,w=w,kap=[val(17+c) for c in C],start={"d":0,"z":4},strict=[1,1])
print("brute:",A.test("ALT",sol,100000))
m,v=A.build("ALT",n,1,6,"all",symmetry=False)
for x in "ab":
    for j in range(n):
        m.Add(v["Tb"][x][j][t[x][j]]==1); m.Add(v["wt"][x][j]==w[x][j])
for j in range(n): m.Add(v["kap"][j]==sol["kap"][j])
m.Add(v["St"]["z"][4]==1)
s=cp_model.CpSolver(); s.parameters.num_workers=8; t0=time.time(); print(s.StatusName(s.Solve(m)), time.time()-t0)
# a deliberately wrong variant must be rejected
m,v=A.build("ALT",n,1,6,"all",symmetry=False)
for x in "ab":
    for j in range(n):
        m.Add(v["Tb"][x][j][t[x][j]]==1); m.Add(v["wt"][x][j]==w[x][j])
for j in range(n): m.Add(v["kap"][j]==(sol["kap"][j] if j!=6 else 4))
m.Add(v["St"]["z"][4]==1)
print(s.StatusName(s.Solve(m)))
