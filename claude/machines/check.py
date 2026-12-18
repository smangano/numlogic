# check.py - brute-force check of the certificates in a prove.py output file, and of the Collatz encoding
import sys
from show import dec,step
n=int(sys.argv[1]); bad=0; tot=0
for line in open(sys.argv[2]):
    p=line.split(None,1); code=int(p[0]); rest=p[1]
    if rest.startswith('None'): continue
    j,k,w0=eval(rest[:rest.index(')')+1]); T=dec(code,n); tot+=1
    for x in range(1<<11):
        y=x
        for _ in range(j): y=step(T,n,y)
        z=y
        for _ in range(k): z=step(T,n,z)
        if z.bit_length()>max(y.bit_length(),w0): bad+=1; print("FAIL",code,x); break
print("certificates checked",tot,"failures",bad)
# shortcut Collatz as a 5-state machine: 0 start, 1 copy, 2..4 carry s=0,1,2 of 3x+1
C={(0,0):(1,0),(0,1):(4,0),(1,0):(1,0),(1,1):(1,1)}
for s in range(3):
    for b in range(2): C[2+s,b]=(2+(b+s)//2+b,(b+s)%2)
assert all(step(C,5,x)==(x//2 if x%2==0 else (3*x+1)//2) for x in range(1,20000))
print("5-state table reproduces shortcut Collatz for x<20000")
