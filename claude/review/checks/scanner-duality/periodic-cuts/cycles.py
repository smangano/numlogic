import sys
R=sys.argv[1]; sys.path.insert(0,R+'/experiments')
from SmallMachine1494Holdout import PERIOD_24
T=[[(0,0),(1,1)],[(2,1),(0,0)],[(0,1),(0,0)]]
def F(x):
    q=o=0; n=x.bit_length()+2
    for i in range(n): q,b=T[q][x>>i&1]; o|=b<<i
    assert T[q][0]==(0,0) and q==0
    return o>>1
import csv
rows=list(csv.reader(open(R+'/results/1494-periodic-cuts.csv')))[1:]
for r in rows:
    x=int(r[1],16); C=[x]
    while (y:=F(C[-1]))!=x: C.append(y)
    W=max(y.bit_length() for y in C)
    print(len(C),W,*[bin(y)[2:].zfill(W)[::-1] for y in C])
