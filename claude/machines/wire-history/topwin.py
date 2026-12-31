"""Top-window abstraction of one tick: node = top m wires (top wire is 1), move = any state entering the window.
Edge weight = change of width. Unknown wires that slide in from below are free.
Reports the largest total weight of a path (None if a positive cycle exists) and, for --grow S,
the least mean weight over cycles reachable from a given start word when the tick is the head map above zeros."""
import sys
import sys, os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
from ramp import dec
def step(T,m,win,s):
    # win: tuple of m bits low->high, top is 1. returns list of (newwin, dw)
    q=s;out=[]
    for b in win:
        q2,o=T[q,b];out.append(o);q=q2
    for _ in range(3):
        q2,o=T[q,0];out.append(o);q=q2
    while out and out[-1]==0: out.pop()
    dw=len(out)-m          # relative to window top position, before the global drop (drop does not change top index bookkeeping: handled by caller)
    if len(out)>=m: return [(tuple(out[-m:]),dw)]
    k=m-len(out);res=[]
    for fill in range(1<<k):
        low=[(fill>>i)&1 for i in range(k)]
        res.append((tuple(low+out),dw))
    return res
def graph(T,m,starts,states=(0,1,2)):
    E={};todo=list(starts);seen=set(starts)
    while todo:
        w=todo.pop();E[w]=[]
        for s in states:
            for nw,dw in step(T,m,w,s):
                E[w].append((nw,dw))
                if nw not in seen: seen.add(nw);todo.append(nw)
    return E
def maxpath(E,shift):
    # Bellman-Ford style: longest path weight with weights dw-shift; None if positive cycle
    d={v:0 for v in E}
    for it in range(len(E)+2):
        ch=False
        for v in E:
            for nw,dw in E[v]:
                if d[v]+dw-shift>d[nw]: d[nw]=d[v]+dw-shift;ch=True
        if not ch: return max(d.values())
    return None
def minmean(E,lo=0.0,hi=3.0):
    # least mean cycle weight via binary search on negative cycle detection
    def neg(mu):
        d={v:0.0 for v in E}
        for it in range(len(E)+2):
            ch=False
            for v in E:
                for nw,dw in E[v]:
                    if d[v]+dw-mu<d[nw]-1e-12: d[nw]=d[v]+dw-mu;ch=True
            if not ch: return False
        return True
    for _ in range(30):
        mid=(lo+hi)/2
        if neg(mid): hi=mid
        else: lo=mid
    return lo
if __name__=="__main__":
    m=int(sys.argv[1])
    for code in map(int,sys.argv[2:]):
        T=dec(code)
        import itertools
        starts=[tuple(w)+(1,) for w in itertools.product((0,1),repeat=m-1)]
        E=graph(T,m,starts)
        # one tick of F: width change = dw - 1 (the drop) when measured on the whole word
        print(code,m,'nodes',len(E),'largest rise',maxpath(E,1),flush=True)
