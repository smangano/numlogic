"""Check of the two conditional laws in notes/1494-weighted-strip.md (PR 113), by exhaustive enumeration of all n-bit inputs, with my own tick."""
import sys
from fractions import Fraction as Fr
from front import tick
n = int(sys.argv[1]); tot = 0
c = {}
for v in range(1 << (n-1)):
    x = [(v >> i) & 1 for i in range(n-1)] + [1]
    y = tick(x); m1 = 'G' if len(y) == n+1 else 'S'; b1 = y[-2]
    z = tick(y); m2 = 'G' if len(z) == len(y)+1 else 'S'; b2 = z[-2]
    k = (m1, b1, m2, b2); c[k] = c.get(k, 0) + 1; tot += 1
P = lambda f: sum(v for k, v in c.items() if f(k))
print("inputs", tot)
print("P(first move G) =", P(lambda k: k[0]=='G')/tot, "(4/7 = %.5f)" % (4/7))
print("bit under the top after tick one: P(0) =", P(lambda k: k[1]==0)/tot, "| P(top 10 and first move S) =", P(lambda k: k[0]=='S' and k[1]==0)/tot, "| P(first move G and bit 1) =", P(lambda k: k[0]=='G' and k[1]==1)/tot)
a = P(lambda k: k[0]=='S' and k[1]==0)
print("given top 10 after an S: G then bit 1: %.5f (5/7 = %.5f), S then bit 1: %.5f (2/7 = %.5f), any then bit 0: %.5f" % (P(lambda k: k[:2]==('S',0) and k[2:]==('G',1))/a, 5/7, P(lambda k: k[:2]==('S',0) and k[2:]==('S',1))/a, 2/7, P(lambda k: k[:2]==('S',0) and k[3]==0)/a))
g = P(lambda k: k[0]=='G')
print("given first move G: G then bit 1: %.5f (2/3), S then bit 0: %.5f (1/3), other: %.5f" % (P(lambda k: k[0]=='G' and k[2:]==('G',1))/g, P(lambda k: k[0]=='G' and k[2:]==('S',0))/g, P(lambda k: k[0]=='G' and k[2:] in (('G',0),('S',1)))/g))
s1 = P(lambda k: k[0]=='S' and k[1]==1)
print("for contrast, bit 1 after a first move S (prob %.4f): next G %.5f" % (s1/tot, P(lambda k: k[:2]==('S',1) and k[2]=='G')/s1))
print("true mean gain of the second tick: %.5f" % ((P(lambda k: k[2]=='G') - 2*P(lambda k: k[2]=='S'))/tot), "| comparison process claims +1/28 = %.5f" % (1/28))
