import sys, itertools
sys.path.insert(0,'/Users/salmangano/ai/numlogic/claude/machines')
from show import dec
T=dec(315,3)
dfa=[1, 2, 3, 0, 4, 4, 1, 0, 3, 2]; pr=[2,1,1,2,1,1,3,1,1,3]; fin=[0,0,1,0,0]
def flush(q): return T[q,0][1]+2*T[T[q,0][0],0][1]
def scan(q,x):
    if x==0: return flush(q)
    b=x&1; return T[q,b][1]+2*scan(T[q,b][0],x>>1)
def price(a,x):
    if x==0: return fin[a]
    b=x&1; return pr[2*a+b]+price(dfa[2*a+b],x>>1)
# dead pairs: scan q2 (scan q1 x)=0 for all x  (greatest fixpoint)
dead={(q1,q2) for q1 in range(3) for q2 in range(3) if scan(q2,scan(q1,0))==0}
ch=True
while ch:
    ch=False
    for (q1,q2) in list(dead):
        for b in (0,1):
            p1,o1=T[q1,b]; p2,z=T[q2,o1]
            if z!=0 or (p1,p2) not in dead: dead.discard((q1,q2)); ch=True; break
print("dead pairs",dead)
def succ(node,b):
    q1,q2,a,r=node
    p1,o1=T[q1,b]; p2,z=T[q2,o1]
    return (p1,p2,dfa[2*a+b],dfa[2*r+z]), z
# start nodes
starts={}
for b0 in (0,1):
    for b1 in (0,1):
        q1=T[0,b0][0]; a1=dfa[b0]
        q1b,o1=T[q1,b1]; q2=T[0,o1][0]; a2=dfa[2*a1+b1]
        starts[(b0,b1)]=((q1b,q2,a2,0), pr[b0]+pr[2*a1+b1])
nodes=set(); todo=[s for s,_ in starts.values()]
while todo:
    u=todo.pop()
    if u in nodes: continue
    nodes.add(u)
    for b in (0,1): todo.append(succ(u,b)[0])
print("nodes",len(nodes), "dead among", sum((u[0],u[1]) in dead for u in nodes))
def end1(u):
    q1,q2,a,r=u
    return price(r,scan(q2,scan(q1,1)))-pr[2*a+1]-fin[dfa[2*a+1]]
c={u:end1(u) for u in nodes}
for it in range(len(nodes)+3):
    ch=False
    for u in nodes:
        q1,q2,a,r=u
        for b in (0,1):
            v,z=succ(u,b)
            val=pr[2*r+z]-pr[2*a+b]+c[v]
            if val>c[u]: c[u]=val; ch=True
    if not ch: break
print("converged",not ch, "range",min(c.values()),max(c.values()))
for k,(u,budget) in starts.items(): print("start",k,u,"c",c[u],"budget",budget, c[u]<=budget)
# brute validate lemma
bad=0
for u in nodes:
    q1,q2,a,r=u
    for x in range(1,1<<11):
        if price(r,scan(q2,scan(q1,x)))>price(a,x)+c[u]: bad+=1
print("lemma violations",bad)
import json; json.dump({"c":[[list(u),c[u]] for u in sorted(nodes)]},open("credit.json","w"))
