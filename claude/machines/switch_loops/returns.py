"""returns.py - explicit positive returns to residue 0 built from a rational loop (see loops.py).
For width k and a parity word: find the loop, a shortest path from 0 to it and a shortest path back
(breadth-first search over all 2^k residues, from ../../../claude/fourier/switch/graph.py), then repeat the loop
often enough to pay for both paths.  The joined control word is replayed with exact integers.
Run: python3 -B returns.py 24 0111 25 1011 26 011110"""
import sys
sys.path.insert(0, "../../../claude/fourier/switch")
from graph import bfs, walk
from loops import loop

def build(k, word):
    w = tuple(map(int, word)); ctrl, starts = loop(w, k); A = starts[0]
    out, _ = bfs(0, A, k); back, _ = bfs(A, 0, k)
    assert out is not None and back is not None
    e1, w1, _ = walk(0, out, k); e2, w2, _ = walk(A, back, k); e3, w3, _ = walk(A, ctrl, k)
    assert (e1, e2, e3) == (A, 0, A) and w3 > 0
    laps = (-(w1 + w2)) // w3 + 1 if w1 + w2 <= 0 else 0
    full = out + ctrl * laps + back
    end, wt, _ = walk(0, full, k); assert end == 0 and wt > 0
    return A, out, w1, ctrl, w3, laps, back, w2, wt, len(full)

if __name__ == "__main__":
    a = sys.argv[1:]
    for k, word in zip(a[0::2], a[1::2]):
        A, out, w1, ctrl, w3, laps, back, w2, wt, n = build(int(k), word)
        print("k=%s word %s loop at %d controls %s weight %+d" % (k, word, A, ctrl, w3))
        print("   0 to loop: %s (%+d)   loop to 0: %s (%+d)   laps %d   total %d pairs, weight %+d" % (out, w1, back, w2, laps, n, wt), flush=True)
