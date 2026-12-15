import sys
from show import dec
from prove import certify
n=3; done=0
combos=[(4,1),(5,1),(4,2),(6,1),(5,2),(4,3),(7,1),(6,2)]
for line in open('hold3.txt'):
    code=int(line); T=dec(code,n); r=None
    for j,k in combos:
        for w0 in (2,8):
            if certify(T,n,j,k,w0): r=(j,k,w0);break
        if r: break
    print(code,r,flush=True)
