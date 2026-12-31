"""One fixed average of the last eight prices cannot prove reader 106 at the charges below: least excess over random repeated words."""
import random,sys
import numpy as np
from scipy.optimize import linprog
R=[((13820//6**i%6)//2,(13820//6**i%6)%2) for i in range(6)]
def cyc(v,dst):
    q=[0]*8;a=[0]*9;t=np.zeros((9,6));seen={}
    for r in range(300):
        k=(tuple(q),tuple(a))
        if r*len(v)>=8:
            if k in seen: return (t-seen[k])/len(v)
            seen[k]=t.copy()
        for j,b in enumerate(v):
            J=r*len(v)+j
            for i in range(9):
                if J<i:break
                k=2*a[i]+b;t[i][k]+=1;a[i]=dst[k]
                if i<8:q[i],b=R[2*q[i]+b]
random.seed(1);words=[]
while len(words)<6000:
    L=random.randint(3,40);v=[random.random()<random.choice([.2,.5,.8]) for _ in range(L)];words.append([int(x) for x in v])
for dst,w in (((1,1,0,2,1,0),(22,1,17,1,20,1)),((1,1,1,2,1,0),(53,4,25,4,45,4))):
    C=[c for v in words if (c:=cyc(v,dst)) is not None]
    A=np.array([[(c[8]-c[i])@np.array(w) for i in range(8)] for c in C])
    s=linprog([0]*8+[1],A_ub=np.hstack([A,-np.ones((len(A),1))]),b_ub=np.zeros(len(A)),A_eq=[[1]*8+[0]],b_eq=[1],bounds=[(0,1)]*8+[(0,None)])
    print(dst,"words",len(C),"least excess of one fixed average",s.fun,np.round(s.x[:8],3),"max of min",A.min(axis=1).max())
    # is x8 density ever strictly between? count windows where max is attained only at one tick
    B=np.array([c@np.array(w) for c in C]);print(" density orbits sample",np.round(B[:3],2).tolist())
