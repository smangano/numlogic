"""Build a certificate for draft A's check on 14247 from the smallest stacked reader (the states of seven ticks),
then have the examiner accept the draft and replay the instance. No model and no change to the draft."""
import json,sys,time
sys.path.insert(0,'.')
def table(c):
    return [[(c//6**(2*q+b)%6//2, c//6**(2*q+b)%6%2) for b in (0,1)] for q in range(3)]
def scan(t,q,y):
    r=s=0
    while y: n,o=t[q][y&1]; r|=o<<s; q=n; y>>=1; s+=1
    r|=t[q][0][1]<<s; return r|t[t[q][0][0]][0][1]<<(s+1)
def reader(t,m):
    ids={():0}; L=[()]; T=[]
    for s in L:
        row=[]
        for b in (0,1):
            c,r=b,[]
            for q in s: n,o=t[q][c]; r.append(n); c=o
            if len(s)<m: r.append(t[0][c][0])
            r=tuple(r)
            if r not in ids: ids[r]=len(L); L.append(r)
            row.append(ids[r])
        T.append(row)
    return T
def certificate(c,T):
    t=table(c)
    E=[]; seen=set()
    def add(e):
        if e not in seen: seen.add(e); E.append(e)
    for v in (0,1): add((T[0][v],t[0][v][0],0))
    for a,q,b in E:
        for v in (0,1): n,o=t[q][v]; add((T[a][v],n,T[b][o]))
    H=[{0} for _ in T]; work=[(a,0) for a in range(len(T))]; by={}
    for a,q,b in E: by.setdefault(a,[]).append((q,b))
    for a,y in work:
        for q,b in by.get(a,()):
            z=scan(t,q,y)//2; to=T[b][t[q][y&1][1]]
            if z not in H[to]:
                H[to].add(z); work.append((to,z)); assert len(work)<10**5
    top=max(map(max,H)); rows=[]
    for i in range(max(len(T),len(E))):
        mv=T[i] if i<len(T) else [0,0]
        rows.append([*mv,*E[i%len(E)],top,*(sorted(H[i]-{0}) if i<len(T) else [])])
    return rows
def form_b(c,T):
    """Draft B's layout: row p holds one triple (read state+1, scanner state, written state+1), then the moves and the heads."""
    a=certificate(c,T); t=table(c); n=len(T); H=[[y for y in r[6:] if y] for r in a[:n]]
    K=[(1,0,0)]+[(x+1,q,y+1) for x,q,y in dict.fromkeys(tuple(r[2:5]) for r in a)]
    rows=[]
    for p in range(max(n+1,len(K))):
        k=K[p%len(K)]
        if 1<=p<=n: rows.append([*k,T[p-1][0]+1,T[p-1][1]+1,*H[p-1]])
        else: rows.append([*k,0,0])
    return rows
if __name__=='__main__':
    T=json.load(open(sys.argv[2])); name=sys.argv[1]
    d=(certificate if name=='A' else form_b)(14247,T); print(name,len(T),'reader states,',len(d),'rows,',sum(map(len,d)),'integers',flush=True)
    from oel import examiner
    obj=json.loads(open(f'examples/d2/examiner/completion/{name}.txt').read())
    with examiner.library() as bank, examiner.admit(bank,obj) as s:
        print(name,'rule accepted',flush=True); t0=time.time()
        try: examiner.apply(s,[dict(code=14247,data=d)]); print(name,'every orbit of 14247 is bounded, accepted in Lean, %.0f s'%(time.time()-t0))
        except Exception as e: print(name,type(e).__name__,str(e)[:300],'%.0f s'%(time.time()-t0))
