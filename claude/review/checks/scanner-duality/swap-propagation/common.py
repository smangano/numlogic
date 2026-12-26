import os
def step(x):
    q=o=i=0
    while x>>i or q:
        e=1494//6**(2*q+(x>>i&1))%6; o|=(e&1)<<i; q=e>>1; i+=1
    return o>>1
def orbit(x):
    r=[x]
    while True:
        y=step(r[-1])
        if y==x: return r
        r.append(y); assert len(r)<1000
def load():
    """name -> smallest integer; P01..P14 (period 12), C01..C28 (period 24), D (48)"""
    d=os.path.dirname(os.path.abspath(__file__))
    return {k:int(v,16) for k,v in (l.split() for l in open(os.path.join(d,"cycles.txt")))}
