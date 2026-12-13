import sys

import dwa
from ortools.sat.python import cp_model
# Codex's ALT certificate as a DWA: registers V_1..V_16 (index j-1), B = 16, sink = 17
n=17; p=17
def val(x): return (x & -x).bit_length()-1
t={x:[] for x in "abefg"}; w={x:[] for x in "abefg"}
for radix,alpha in ((2,"ab"),(3,"efg")):
    for dgt,name in enumerate(alpha):
        for j in range(1,17):
            k,r=divmod(j+p*dgt,radix)
            if r==0: t[name].append(k-1); w[name].append(int(radix==2))
            else: t[name].append(17 if radix==2 else 16); w[name].append(0)
        t[name].append(16); w[name].append(radix-1)
kap=[val(p+j) for j in range(1,17)]+[6]
sol=dict(n=n,t=t,w=w,kap=kap,start={'d':7,'z':8},strict=[1,1])
print(dwa.verify("ALT",sol))
