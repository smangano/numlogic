"""X[h+1][t] = X[h][t+1] ^ (X[h-1][t+1] & (X[h][t] | X[h-1][t])) on random orbits of 1494 (about 5 s).
Row -1 is the parity row delayed by one tick: X[-1][t+1] = X[0][t]."""
import random
from common import step
random.seed(3); bad=n=0
for _ in range(400):
    T=[random.getrandbits(random.randrange(1,200))]
    for _ in range(12): T.append(step(T[-1]))
    b=lambda h,t:(T[t]>>h)&1
    for t in range(12):
        for h in range(210):
            lo1=b(h-1,t+1) if h else b(0,t); lo0=b(h-1,t) if h else (b(0,t-1) if t else 0)
            n+=1; bad+=b(h+1,t)!=(b(h,t+1)^(lo1&(b(h,t)|lo0)))
print("cells",n,"violations",bad)
