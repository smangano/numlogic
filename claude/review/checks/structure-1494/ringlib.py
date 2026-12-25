"""Helpers shared by the ring-search checks for machine 1494."""
from scan import F, Sinv
def rebuild(word):
    """Natural-number cycle element whose parity word (low bit of each row) is `word`, or None."""
    p=len(word); o=[int(ch) for ch in word]
    x=0
    for it in range(400):
        for t in range(p-1,-1,-1):
            x=Sinv(2*x+o[t])          # x_t = S^-1(2 x_{t+1} + o_t)
        x&=(1<<(p*(it+1)))-1          # only the low p*(it+1) bits are determined so far
        if it%4==3:
            y=x
            for _ in range(p): y=F(y)
            if y==x: return x
    return None
def rows(x):
    r=[x]; y=F(x)
    while y!=x: r.append(y); y=F(y)
    return r
def load(fn):
    """Cycles (as row lists) from the 'D time word' lines of ring.c output."""
    seen=set(); cyc=[]
    for line in open(fn):
        if not line.startswith('D '): continue
        word=line.split()[2]; p=len(word)
        canon=min(word[i:]+word[:i] for i in range(p))
        if canon in seen: continue
        seen.add(canon); x=rebuild(canon)
        assert x is not None, canon
        r=rows(x)
        assert ''.join(str(z&1) for z in r)*(p//len(r))==canon
        cyc.append(r)
    return cyc
