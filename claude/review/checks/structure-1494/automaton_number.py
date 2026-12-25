# BGKMNSS numbering: state i = sigma^{a_i1}(a_i2, a_i3); Number = a12+3a13+9a22+27a23+81a32+243a33+729(a11+2a21+4a31)+1
from itertools import permutations
def number(A):
    # A: list of (eps, n0, n1) for states 0,1,2
    (e0,a,b),(e1,c,d),(e2,e,f)=A
    return a+3*b+9*c+27*d+81*e+243*f+729*(e0+2*e1+4*e2)+1
base=[(0,0,1),(1,2,0),(1,0,0)]   # a=(a,b), b=sigma(c,a), c=sigma(a,a)
print("number",number(base))
def relabel(A,p):
    B=[None]*3
    for i in range(3):
        e,x,y=A[i]; B[p[i]]=(e,p[x],p[y])
    return B
def swapletters(A):
    # conjugate by the automorphism swapping 0<->1 at every level: state (e; x0,x1) -> (e; x1,x0)
    return [(e,y,x) for (e,x,y) in A]
def inverse(A):
    # inverse automaton: state q^{-1}: on input letter out(q,b) go to (q|b)^{-1}, output b
    B=[]
    for (e,x,y) in A:
        if e==0: B.append((0,x,y))
        else: B.append((1,y,x))
    return B
best=10**9; seen=set()
forms=[base, swapletters(base), inverse(base), swapletters(inverse(base))]
for F in forms:
    for p in permutations(range(3)):
        n=number(relabel(F,p)); seen.add(n); best=min(best,n)
print(sorted(seen)); print("minimal",best)
