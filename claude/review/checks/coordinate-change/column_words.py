"""Column words of scanner 1494: the list of scanner states down one column of the tick diagram.

Coordinate-change thread, 24 December 2026.  python3 -B claude/review/checks/coordinate-change/column_words.py
Checks the column step against the real tick (widths, x < 3000, 400 ticks) and prints a short orbit.
"""
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "machines"))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import random
from show import dec, step
T=dec(1494,3)
def dstep(U, z=0, strip=True):
    out=[]
    for q in U:
        q2,y=T[q,z]; out.append(q2); z=y
    out.append(0)
    if strip:
        i=0
        while i<len(out) and out[i]==0: i+=1
        out=out[i:]
    return tuple(out)
def col(x, start=0):
    """U after feeding all bits of x (start = state of fresh scanners is always A; machine start state `start`)."""
    W=()
    n=x.bit_length()
    W=(start,)
    for d in range(n):
        z=(x>>d)&1; out=[]
        for q in W:
            q2,y=T[q,z]; out.append(q2); z=y
        out.append(start); W=tuple(out)
    return W
S="ABC"
def show(U): return ''.join(S[q] for q in U)
if __name__=="__main__":
    # check widths
    bad=0
    for x in range(1,3000):
        W=col(x); n=x.bit_length()
        # orbit widths
        o=[x]
        for t in range(400): o.append(step(T,3,o[-1]))
        mw=max(v.bit_length() for v in o)
        U=W; i=0
        while i<len(U) and U[i]==0: i+=1
        U=U[i:]; ml=len(U)
        for d in range(400):
            U=dstep(U); ml=max(ml,len(U))
        if not(ml-1<=mw<=max(ml-1,n)): bad+=1; print(x,mw,ml)
    print("bad",bad)
    U=(1,)
    for i in range(30):
        print(show(U)); U=dstep(U)
