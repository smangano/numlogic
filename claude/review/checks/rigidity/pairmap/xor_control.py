"""Check of Codex's delay control (board, 28 Dec 01:51 UTC): P(a,b) = (b ^ Sa, a), unique lift Q(x,y) = (y, x ^ Sy) on one-sided streams.
A difference supported on positions [lo, N) at depth 0; A(n, i) = first track after n lifts.  A policy with the differing block
invisible at the first cut needs A(n, 0) = 0 for n = 1..D.  For each N and block [lo, N): the largest D for which some nonzero
difference keeps A(n,0) = 0 for all 1 <= n <= D  (so lookahead fails only from depth D + 1)."""
import itertools
def survive(N, lo, DMAX=200):
    best = 0
    for bits in itertools.product((0, 1), repeat=2*(N-lo)):
        if not any(bits): continue
        x = [0]*lo + list(bits[:N-lo]); y = [0]*lo + list(bits[N-lo:])
        n = 0
        while n < DMAX:
            x, y = y, [x[i] ^ (y[i+1] if i+1 < N else 0) for i in range(N)]; n += 1
            if x[0]: break
        else: n = DMAX + 1
        best = max(best, n - 1)
    return best
# sanity: P(Q(x,y)) = (x,y) on random streams
import random
for _ in range(100):
    N = 8; x = [random.randint(0,1) for _ in range(N)]; y = [random.randint(0,1) for _ in range(N)]
    qx, qy = y, [x[i] ^ (y[i+1] if i+1 < N else 0) for i in range(N)]
    px, py = [qy[i] ^ (qx[i+1] if i+1 < N else 0) for i in range(N)], qx
    assert (px, py) == (x, y)
print("P(Q) = identity: ok")
for L in (1, 2):
    for k in range(0, 6 if L == 1 else 4):
        N = (k+1)*L
        print(f"L {L} k {k} N {N}: some nonzero difference in the last block keeps the boundary equal through depth {survive(N, k*L)} (N + 1 = {N+1}, N + L - 1 = {N+L-1}, 2N = {2*N})")
