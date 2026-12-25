"""How long can the top of a row of table 1494 follow the glider's moves, whatever lies below?

Model: only the top bit of the row is known (a single 1).  At every tick the scan enters that column in an
arbitrary state (this covers every lower part, as long as the low end has not been dropped up to that column,
i.e. for rows at least as wide as the number of ticks followed).  Keep the branches whose width changes
follow the periodic move sequence +1 +1 -2 +1 (G G S G) of the glider, started at each of its four phases.
Widths here are of the scan without the drop, so the moves read +2 +2 -1 +2.
"""
import sys
def scan_from(bits, q):
    out=[]
    for b in bits:
        if q==0: o=b; q=1 if b else 0
        elif q==1: o=b^1; q=2 if o else 0
        else: o=b^1; q=0
        out.append(o)
    while q!=0:
        if q==1: out.append(1); q=2
        else: out.append(1); q=0
    while out and out[-1]==0: out.pop()
    return tuple(out)
pat=[2,2,-1,2]
T=int(sys.argv[1]) if len(sys.argv)>1 else 80
for phase in range(4):
    cur={(1,)}
    line=[]
    last=0
    for t in range(T):
        d=pat[(t+phase)%4]
        nxt=set()
        for cfg in cur:
            for q in (0,1,2):
                o=scan_from(cfg,q)
                if len(o)==len(cfg)+d: nxt.add(o)
        cur=nxt
        line.append(len(cur))
        if not cur: break
        last=t+1
    print(f"phase {phase} (moves start {'GGSG'[phase:]+'GGSG'[:phase]}): survivors per tick {line[:60]}{' ...' if len(line)>60 else ''}  -> longest window {last} ticks", flush=True)
