"""Second, independent computation of the window certificate for 14247 (see f14247_window.py for the statement).

Run from the repository root:
    python3 -B claude/review/checks/f14247_window_numpy.py            windows 18 and 21, with assertions (about 40 s)
    python3 -B claude/review/checks/f14247_window_numpy.py 1 23       the whole table, G and F (about 6 minutes)

Differences from f14247_window.py: the scanner table is written out by hand, state lists are 2-bit codes in
numpy arrays, the closure is a sorted-array union, and the zero tail is run forward for every list at once.
"G" is the scanner started in C with nothing deleted (the map of PR 67).  "F" is the real tick.
"""
import sys, time
import numpy as np
NXT = np.array([[1, 2], [2, 2], [2, 0]], dtype=np.uint64)   # A=0, B=1, C=2 ; [state][input bit]
OUT = np.array([[1, 0], [1, 1], [0, 1]], dtype=np.uint64)

def column(codes, bits, m):
    new = np.zeros_like(codes); b = bits.copy()
    for j in range(m):
        q = (codes >> np.uint64(2 * j)) & np.uint64(3)
        new |= NXT[q, b] << np.uint64(2 * j)
        b = OUT[q, b]
    return new, b

def start_F(m):
    cur = np.array([0], dtype=np.uint64)
    for k in range(m):                       # scanner k+1 starts in A (code 0) at column k
        both = [column(cur, np.full(cur.shape, bit, dtype=np.uint64), k + 1)[0] for bit in (0, 1)]
        cur = np.unique(np.concatenate(both))
    return cur

def closure(start, m):
    seen = np.unique(start); frontier = seen
    while frontier.size:
        both = [column(frontier, np.full(frontier.shape, bit, dtype=np.uint64), m)[0] for bit in (0, 1)]
        cand = np.unique(np.concatenate(both))
        fresh = cand[~np.isin(cand, seen, assume_unique=True)]
        seen = np.union1d(seen, fresh); frontier = fresh
    return seen

def overflow(S, m):
    allC = np.uint64(sum(2 << (2 * j) for j in range(m)))
    cur = S.copy(); last = np.zeros(S.shape, dtype=np.int64); zero = np.zeros(S.shape, dtype=np.uint64)
    for i in range(1, 4 * m + 12):
        cur, b = column(cur, zero, m)
        last[b == 1] = i
        if (cur == allC).all(): return int(last.max())
    raise SystemExit("zero tail did not settle")

t0 = time.time()
if len(sys.argv) == 3:
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    print("m | G: lists, e | F: start lists, lists, e, e - m")
    for m in range(lo, hi + 1):
        SG = closure(np.array([sum(2 << (2 * j) for j in range(m))], dtype=np.uint64), m)
        st = start_F(m); SF = closure(st, m); eF = overflow(SF, m)
        print(m, "|", SG.size, overflow(SG, m), "|", st.size, SF.size, eF, eF - m, "| seconds", round(time.time() - t0)); sys.stdout.flush()
else:
    for m, lists, e in ((18, 87444, 18), (21, 318514, 20)):
        st = start_F(m); SF = closure(st, m); eF = overflow(SF, m)
        assert (SF.size, eF) == (lists, e), (m, SF.size, eF)
        print(f"m = {m}: {st.size} start lists, {SF.size} reachable lists, e = {eF}: F^{m}(x) < 2^(L {eF - m:+d}) for x < 2^L, L >= {m}")
    print(f"done in {round(time.time() - t0)} s")
