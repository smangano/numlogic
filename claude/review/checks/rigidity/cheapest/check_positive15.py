import sys
k=15; L=open('filter_15.txt').read().split('\n'); n,dead=map(int,L[0].split()); Tb=[list(map(int,r.split())) for r in L[1:n+1]]
def run(q,s):
    for a in s:
        q=Tb[q][a]
        if q==dead: return dead
    return q
v="1233232102023030212002330021000223332323002122102230303000210212023233000"; col="9d5b381ac451abd007ce40781c4523e4596b381abd1aceac4596abd00007c4522381ab3e40"
w=[int(c) for c in v]; N=len(w); assert len(col)==N+1; P=[0]
for a in w: P.append(Tb[P[-1]][a])
assert dead not in P
bad=sum(1 for i in range(N+1) for j in range(i+1,N+1) if col[i]==col[j] and (run(P[i],w[j:])==dead or run(P[j],w[i:])==dead))
same=sum(1 for i in range(N+1) for j in range(i+1,N+1) if col[i]==col[j])
succ=sum(1 for i in range(N) for j in range(i+1,N) if col[i]==col[j] and w[i]==w[j] and col[i+1]!=col[j+1])
print("colours used",len(set(col)),"| same-colour pairs",same,"(ordered",2*same,") | failed splices among them",bad,"| successor violations",succ)
# powers: does the colouring survive loops? pairs of equal colour i<j: x y^n z for n=3..8
pw=0; ex=None
for i in range(N+1):
    for j in range(i+1,N+1):
        if col[i]!=col[j]: continue
        q=P[j]
        for nn in range(2,9):      # nn = number of copies of w[i:j]; P[j] already holds one (corrected after Codex, 22:02 UTC)
            q=run(q,w[i:j])
            if q==dead or run(q,w[j:])==dead: pw+=1; ex=ex or (i,j,nn); break
print("same-colour pairs broken by a power 2..8 (copies of the loop):",pw,"first",ex)
