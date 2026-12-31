# the scan in the coordinate where a number is the word of its past list (entry m -> 1^m 0):
# P: 0/0->P 1/1->Q ; Q: 1/0->stop 0/1->R ; R: 0/1->P,P,P 1/0->Q ; tick: 1r -> Q(r), 0r -> P(P(r))
import sys
from ell import *
import random
def code(x):
    s=''
    for m in ell(x): s+='1'*m+'0'
    return s.rstrip('0')
def act(st,w):
    """apply one state to a finite word (infinite zeros behind)"""
    if st=='P':
        # copy zeros, then 1 and Q
        i=0
        while i<len(w) and w[i]=='0': i+=1
        if i>=len(w): return ''
        return w[:i]+'1'+act('Q',w[i+1:])
    c=w[0] if w else '0'; r=w[1:]
    if st=='Q': return ('0'+r) if c=='1' else '1'+act('R',r)
    if st=='R':
        if c=='1': return '0'+act('Q',r)
        for _ in range(3): r=act('P',r)
        return '1'+r
def Fh(w):
    if not w: return ''
    return (act('Q',w[1:]) if w[0]=='1' else act('P',act('P',w[1:]))).rstrip('0')
for x in range(1,30000):
    assert act('P',code(x)).rstrip('0')==code(G(x)),x
    assert Fh(code(x))==code(F(x)),x
random.seed(2)
for _ in range(300):
    x=random.getrandbits(160)|1<<159
    assert act('P',code(x)).rstrip('0')==code(G(x)); assert Fh(code(x))==code(F(x))
print("three-state form of the scan and the tick in the list coordinate: checked below 30000 and on 300 wide rows")
