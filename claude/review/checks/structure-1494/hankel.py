"""Is the move sequence of a wide random row of 1494 a function of a small Markov chain?

    gcc -O3 -o topsum topsum.c && ./topsum 8 44 t8.bin && python3 -B hankel.py 8 44 t8.bin        (80 s)

Matrix H[u][v] = P(the first moves are u, then v) with |u| = a and |v| = T - a, from the table of topsum.c (exact up
to the share of undecided tops, about 2e-4 of the mass for T = 8, D = 44).  A process that is a function of a Markov
chain with r states has matrices of rank at most r for every cut; the singular values printed here show no such r."""
import sys, struct
import numpy as np
T, D, fn = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
raw = open(fn, 'rb').read()
cnt = struct.unpack('<%dQ' % ((1 << T) + 1), raw)[:-1]
def gain(code, n):
    g = bin(code).count('1'); return g - 2 * (n - g)
P = np.array([c / 2.0 ** (D - 1) * 2.0 ** (T + gain(i, T)) for i, c in enumerate(cnt)])
print("mass", P.sum())
for a in range(1, T):
    b = T - a
    H = P.reshape(1 << a, 1 << b)
    s = np.linalg.svd(H, compute_uv=False)
    print("past %d future %d: singular values" % (a, b), " ".join("%.2e" % x for x in s[:min(len(s), 16)]))
