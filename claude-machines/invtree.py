# invtree.py - backward analysis of the two minimal five-state maps:
# T (shortcut Collatz) and U (the alternative in paper/small-machine-minimal.md).
# Odd branch on x = 2u+1: scan u from the low wire with a carry in {2,1,0}, starting at 2.
#   carry 2: read 0 -> emit 0, carry 1 ; read 1 -> emit 1, carry 2
#   carry 1: read 0 -> emit 1, carry 0 ; read 1 -> emit 0, carry 2
#   carry 0: read 0 -> emit 0, carry 0 ; read 1 -> emit 1, carry J   (J = 1 for T, 2 for U)
import sys
def fwd(x,J):
    if x%2==0: return x//2
    u=x>>1; c=2; y=0; i=0
    while u>>i or c!=0:
        b=(u>>i)&1
        if c==2: o,c=(0,1) if b==0 else (1,2)
        elif c==1: o,c=(1,0) if b==0 else (0,2)
        else: o,c=(0,0) if b==0 else (1,J)
        y|=o<<i; i+=1
    return y
def final_state(y,J):
    # the decoding automaton on the wires of y, low first
    c=2; u=0; i=0
    while y>>i:
        o=(y>>i)&1
        if c==2: b,c=(0,1) if o==0 else (1,2)
        elif c==1: b,c=(0,0) if o==1 else (1,2)
        else: b,c=(0,0) if o==0 else (1,J)
        u|=b<<i; i+=1
    return c,u
def odd_parent(y,J):
    c,u=final_state(y,J)
    return 2*u+1 if c==0 else None
if __name__=="__main__":
    for J,name in ((1,'T'),(2,'U')):
        assert all(fwd(2*u+1,1)==3*u+2 for u in range(3000))
        # brute-force check of the predecessor rule
        img={}
        for x in range(1,40001,2): img.setdefault(fwd(x,J),[]).append(x)
        for y in range(1,12000):
            p=odd_parent(y,J); assert ([p] if p else [])==img.get(y,[]),(name,y)
        K=int(sys.argv[1]); level={1}; first={1}; seen={1}
        print(name,"depth: solutions of F^k(x)=1 | new at depth k | share of level with an odd parent")
        for k in range(1,K+1):
            nxt=set(); odd=0
            for y in level:
                nxt.add(2*y); p=odd_parent(y,J)
                if p: nxt.add(p); odd+=1
            new=nxt-seen; seen|=nxt
            if k%5==0 or k<=6: print("  %2d %9d %9d  %.4f"%(k,len(nxt),len(new),odd/len(level)))
            level=nxt
        dens=sum(1 for y in range(1,1<<16) if odd_parent(y,J))/(1<<16)
        print("  share of all targets below 2^16 with an odd parent: %.4f"%dens)
