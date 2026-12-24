"""1494, 14031, 18015 = drop the low cell of a running XOR whose carry is cleared after three ones in a row.

Also the inverse scan (Gray code with a run counter mod 3), the token form, and how often the reset fires.
python3 -B claude/review/checks/coordinate-change/xor_reset_form.py     (about 1 min)
"""
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "machines"))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from show import dec, step
def tick(x, start):
    """drop low cell of: running XOR whose accumulator is cleared after three ones in a row.
    start = number of ones already counted (0 for 1494, 1 for 14031, 2 for 18015)."""
    acc = 1 if start else 0; cnt = start; y = 0; i = 0
    while (x >> i) or acc:
        b = ((x >> i) & 1) ^ acc
        if b:
            cnt += 1
            acc = 1
            if cnt == 3: acc = 0; cnt = 0
        else:
            acc = 0; cnt = 0
        if i > 0 and b: y |= 1 << (i-1)
        i += 1
    return y
def inv_scan(y, n):
    """x with scan(x) = y on n cells: x_i = y_i xor [run of ones ending at i-1 has length not divisible by 3]"""
    x=0; run=0
    for i in range(n):
        b=(y>>i)&1
        if b ^ (1 if run%3 else 0): x|=1<<i
        run = run+1 if b else 0
    return x
def scan(x,n):
    acc=0;cnt=0;y=0
    for i in range(n):
        b=((x>>i)&1)^acc
        if b:
            cnt+=1; acc=1
            if cnt==3: acc=0;cnt=0
        else: acc=0;cnt=0
        if b: y|=1<<i
    return y
TOK={'0':'0','11':'10','101':'110','100':'111'}
def tokscan(x,n):
    s=''.join('1' if (x>>i)&1 else '0' for i in range(n))+'000'
    out='';i=0
    while i<n:
        for t in TOK:
            if s.startswith(t,i): out+=TOK[t]; i+=len(t); break
    return sum(1<<j for j,c in enumerate(out[:n]) if c=='1')
if True:
  N=1<<18
for code,start in ((1494,0),(14031,1),(18015,2)):
    T=dec(code,3)
    bad=sum(1 for x in range(N) if step(T,3,x)!=tick(x,start))
    print(code,"tick mismatches below 2^18:",bad)
n=16
print("inverse mismatches:",sum(1 for x in range(1<<n) if inv_scan(scan(x,n),n)!=x))
print("token mismatches:",sum(1 for x in range(1<<n) if tokscan(x,n)!=scan(x,n)))
import random
def resets(x,start=0):
    acc=1 if start else 0;cnt=start;i=0;r=0;inside=0
    n=x.bit_length()
    while (x>>i) or acc:
        b=((x>>i)&1)^acc
        if b:
            cnt+=1;acc=1
            if cnt==3:
                acc=0;cnt=0;r+=1
                if i<n-1: inside+=1
        else: acc=0;cnt=0
        i+=1
    return r,inside
random.seed(5)
tot=0;cells=0;zero=0;ticks=0;ins=0
for rep in range(20):
    x=random.getrandbits(400)|(1<<399)
    for t in range(1500):
        r,i=resets(x); tot+=r; ins+=i; cells+=x.bit_length(); ticks+=1; zero+=(i==0)
        x=tick(x,0)
        if x.bit_length()<60: break
print("resets per cell",tot/cells,"inside the word per cell",ins/cells,"ticks with none inside",zero,"of",ticks)
for c in (11,22,155):
    x=c;o=[]
    while True:
        o.append(resets(x)); x=tick(x,0)
        if x==c: break
    print(c,"period",len(o),"resets (all, inside):",o)
