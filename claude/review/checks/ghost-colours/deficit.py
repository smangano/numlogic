# Deficit d(X) = (largest width in the future orbit of X) - width(X) for simple coloured tapes (hand rule, start A or C).
import sys, gcore
start = sys.argv[1]
def deficit(t):
    orb, mu = gcore.orbit(start, t)
    return max(len(x) for x in orb) - len(t), min(len(x) for x in orb[mu:]), max(len(x) for x in orb[mu:]), mu
print("solid 1^n: n, deficit, cycle widths, ticks to cycle")
for n in range(8, 28): print("  ", n, n % 4, deficit('1' * n))
print("one marked zero: 1^a : 1^b  -> deficit table (rows a=4..15, cols b=4..15)")
for a in range(4, 16): print("  a=%2d " % a, ' '.join('%2d' % deficit('1'*a + ':' + '1'*b)[0] for b in range(4, 16)))
print("same minus the deficit of the solid tape of equal width:")
for a in range(4, 16): print("  a=%2d " % a, ' '.join('%2d' % (deficit('1'*a + ':' + '1'*b)[0] - deficit('1'*(a+b+1))[0]) for b in range(4, 16)))
