"""Machine 1494 helpers: scan S (no drop), tick F and inverse scan on Python integers.
Usage: python3 scan.py X [TICKS]  prints the orbit of X, low bit first, one row per tick."""
def scan_bits(bits, state=0):
    """bits: list low first. returns (out bits, final state). state 0=A,1=B,2=C"""
    out=[]; q=state
    for b in bits:
        if q==0:
            o=b; q=1 if b else 0
        elif q==1:
            o=b^1; q=2 if o else 0
        else:
            o=b^1; q=0
        out.append(o)
    return out,q
def S(x, state=0):
    """scan without drop, on integers"""
    q=state; y=0; i=0
    while (x>>i) or q:
        b=(x>>i)&1
        if q==0:
            o=b; q=1 if b else 0
        elif q==1:
            o=b^1; q=2 if o else 0
        else:
            o=b^1; q=0
        if o: y|=1<<i
        i+=1
    return y
def F(x): return S(x)>>1
def Sinv(y):
    x=0; run=0; i=0
    n=y.bit_length()+2
    for i in range(n):
        b=(y>>i)&1
        if b ^ (1 if run%3 else 0): x|=1<<i
        run = run+1 if b else 0
    return x
def bstr(x,n=None):
    s=''.join('1' if (x>>i)&1 else '.' for i in range(n or max(1,x.bit_length())))
    return s
if __name__=="__main__":
    import sys
    for x in range(1,2000):
        assert Sinv(S(x))==x, x
    x=int(sys.argv[1],0); T=int(sys.argv[2]) if len(sys.argv)>2 else 30
    for t in range(T):
        print(f"{t:4d} {' '*t}{bstr(x)}")
        x=F(x)
