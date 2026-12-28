"""Continuation of family.py: (3) shared bottoms, (4) longest block of consecutive columns common to two cycles anywhere (best rotation),
(5) the tree by shared top, with each cycle's width below its branching point."""
import sys, io, contextlib
with contextlib.redirect_stdout(io.StringIO()):
    sys.argv = ["family.py", "pts.txt"]; import family as f
N, P = f.N, 45
cols = [[n[1] for n in s if any(n[1]) or any(n[0])] for s in N]
def rot(c, g): return c[g:] + c[:g]
print("(3) shared bottom columns (best rotation)")
for a in range(9):
    row = []
    for b in range(9):
        best = 0
        for g in range(P):
            k = 0
            while k < min(len(cols[a]), len(cols[b])) and rot(cols[a][k], g) == cols[b][k]: k += 1
            best = max(best, k)
        row.append(best if a != b else len(cols[a]))
    print("  cycle %d:" % (a + 1), " ".join("%4d" % v for v in row))
print("(4) longest common block of consecutive columns that is neither at the shared top nor at the bottom (best rotation): length, level in a, level in b")
for a in range(9):
    for b in range(a + 1, 9):
        best = (0, 0, 0)
        for g in range(P):
            B = [rot(c, g) for c in cols[a]]; pos = {}
            for j, c in enumerate(cols[b]): pos.setdefault(c, []).append(j)
            for i, c in enumerate(B):
                for j in pos.get(c, []):
                    if len(B) - i == len(cols[b]) - j: continue          # aligned at the top: that is the shared top
                    if i and j and B[i - 1] == cols[b][j - 1]: continue
                    k = 0
                    while i + k < len(B) and j + k < len(cols[b]) and B[i + k] == cols[b][j + k]: k += 1
                    if k > best[0]: best = (k, i, j)
        if best[0] >= 4: print(f"  cycles {a+1},{b+1}: {best}")
