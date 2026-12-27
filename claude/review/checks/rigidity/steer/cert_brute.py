"""Independent exhaustive check of Codex's symbolic-certificate exclusion for small sizes (own code, own lift relation, no SAT).
Candidates: partial deterministic graphs on n live vertices over labels 0..3 (missing edge = dead), language = all walks from vertex 0.
Condition: the walk 1 exists, and every walk w has a child walk v from vertex 0 with first extra bit 0 that projects to 0^d w (either terminal bit)."""
import itertools, sys
# lift relation: (parent label, extra bit a at the current vertex) -> [(child label, next extra bit)]
T=[1494//6**j%6 for j in range(6)]
TR={}
for p,c,a,b in itertools.product((0,1),repeat=4):
    q=T[2*b+a]>>1; eff=0 if q==0 else 1 if q==1 else p
    if eff==c: TR.setdefault((2*p+c,a),[]).append((2*a+b,p^(q!=0)))
def ok(n,d):                      # d[v][x] = next vertex or None
    if d[0][1] is None: return False
    def adv(S,x):
        return frozenset((d[v][o],a2) for v,a in S for o,a2 in TR.get((x,a),[]) if d[v][o] is not None)
    def sat(S):
        S=set(S); todo=list(S)
        while todo:
            s=todo.pop()
            for t in adv([s],0):
                if t not in S: S.add(t); todo.append(t)
        return frozenset(S)
    start=(0,sat([(0,0)])); seen={start}; todo=[start]
    while todo:
        v,S=todo.pop()
        for x in range(4):
            if d[v][x] is None: continue
            S2=adv(S,x)
            if not S2: return False
            st=(d[v][x],S2)
            if st not in seen: seen.add(st); todo.append(st)
    return True
def bad_walk(n,d):              # some walk from a reachable vertex reads 31, 101 or 201 (then no certificate, by the three-factor test)
    reach={0}; todo=[0]
    while todo:
        v=todo.pop()
        for x in range(4):
            u=d[v][x]
            if u is not None and u not in reach: reach.add(u); todo.append(u)
    for v in reach:
        for w in ((3,1),(1,0,1),(2,0,1)):
            u=v
            for x in w:
                u=d[u][x]
                if u is None: break
            else: return True
    return False
n=int(sys.argv[1]); first=sys.argv[2:] and int(sys.argv[2])
tot=good=filt=0
for flat in itertools.product([None]+list(range(n)),repeat=4*n):
    d=[flat[4*v:4*v+4] for v in range(n)]
    if d[0][1] is None or (sys.argv[2:] and d[0][1]!=first): continue
    tot+=1
    if bad_walk(n,d): filt+=1; continue
    good+=ok(n,d)
print(f"{n} live vertices ({n+1} states with the sink){' first edge to '+str(first) if sys.argv[2:] else ''}: candidates with the base step {tot}, removed by the three factors {filt}, certificates {good}",flush=True)
