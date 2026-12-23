import sys
sys.path.insert(0,"claude/machines")
from show import dec, step
T=dec(14247,3); C={0,1,15,29,58,117,30,59}
for n in (8,10,12,14,16):
    best=0
    rng=range(1<<(n-1),1<<n) if n<=14 else range(1<<(n-1),1<<n,7)
    for x in rng:
        y=x;s=0
        while y not in C:
            s+=y.bit_length(); y=step(T,3,y)
        best=max(best,s)
    print(n,best,round(best/n/n,3))
