"""Minimal forbidden words of the d-lift filters of 1494, by length (board, 27 Dec about 18:05 UTC).
Run from experiments/rigidity1494 (uses Codex's symbolic_lifts.image). A word is allowed at depth d if the filter can read it from some
non-dead state; it is minimal forbidden if it is not allowed but both the word without its first and without its last label are.
Depths 6..14 take about 4 minutes (depth 14 alone 45 s to build, 19,047 states)."""
import sys, time
from symbolic_lifts import image
def factors(t, dead, N):
    cur = {(): frozenset(q for q in range(len(t)) if q != dead)}; allowed = [{()}]
    for L in range(1, N + 1):
        nxt = {}
        for w, S in cur.items():
            for a in range(4):
                T = frozenset(t[q][a] for q in S) - {dead}
                if T: nxt[w + (a,)] = T
        cur = nxt; allowed.append(set(cur))
    return allowed
N = 9
for d in range(int(sys.argv[1]) if len(sys.argv) > 1 else 1, int(sys.argv[2]) + 1 if len(sys.argv) > 2 else 15):
    t, dead = image(d); A = factors(t, dead, N)
    mf = [sum(1 for w in A[L-1] for a in range(4) if w + (a,) not in A[L] and (w + (a,))[1:] in A[L-1]) for L in range(1, N + 1)]
    print("depth", d, "states", len(t), "allowed", [len(A[L]) for L in range(1, N + 1)], "minimal forbidden", mf, flush=True)
