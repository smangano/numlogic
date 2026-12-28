"""1494: turn the output of fwd (lines "point j w") into verified cycles and describe them.
For each word w: rebuild the orbit column by column, check F^p(x) = x with the plain scan, find the least period, and group points into cycles.
Then, for the cycles of least period p: widths, least member, and for every pair the number of top columns they share (best rotation).
Usage: python3 analyse.py p points.txt [out.txt]"""
import sys
NX = [[0, 1], [2, 0], [0, 0]]; EM = [[0, 1], [1, 0], [1, 0]]
def F(x):
    q = 0; out = 0; j = 0
    while x >> j or q:
        b = (x >> j) & 1; out |= EM[q][b] << j; q = NX[q][b]; j += 1
    return out >> 1
def rebuild(word, p, limit=100000):
    """rows x_0..x_{p-1} with lowest bits given by word (bit t = tick t), and the list of (states, column) per level"""
    col = [(word >> t) & 1 for t in range(p)]; st = [0] * p; xs = [0] * p; j = 0; nodes = []
    while True:
        nodes.append((tuple(st), tuple(col)))
        for t in range(p): xs[t] |= col[t] << j
        st = [NX[st[t]][col[t]] for t in range(p)]
        col = [col[(t + 1) % p] ^ (1 if st[t] else 0) for t in range(p)]
        j += 1
        if not any(col) and not any(st): return xs, nodes
        if j > limit: return None, None
def main():
    p = int(sys.argv[1]); words = []
    for l in open(sys.argv[2]):
        f = l.split()
        if len(f) == 3 and f[0] == "point": words.append(int(f[2], 16))
    out = open(sys.argv[3], "w") if len(sys.argv) > 3 else sys.stdout
    cyc = {}
    for w in sorted(set(words)):
        xs, nodes = rebuild(w, p)
        assert xs is not None and all(F(xs[t]) == xs[(t + 1) % p] for t in range(p)), hex(w)
        per = next(g for g in range(1, p + 1) if p % g == 0 and all(xs[t] == xs[(t + g) % p] for t in range(p)))
        key = min(xs)
        if key in cyc: print("word %x repeats cycle %x" % (w, key), file=out); continue
        cyc[key] = (per, w, xs, nodes)
    print("points %d, distinct cycles %d; by least period: %s" % (len(words), len(cyc), {g: sum(1 for c in cyc.values() if c[0] == g) for g in sorted(set(c[0] for c in cyc.values()))}), file=out)
    full = sorted((max(x.bit_length() for x in c[2]), k) for k, c in cyc.items() if c[0] == p)
    print("cycles of least period %d: %d" % (p, len(full)), file=out)
    for i, (wd, k) in enumerate(full):
        per, w, xs, nodes = cyc[k]
        zero = [j for j in range(1, len(nodes)) if not any(nodes[j][0])]
        print(" #%d widths %d..%d ones in parity word %d word %x levels with all states 0: %s least member %#x" % (i + 1, min(x.bit_length() for x in xs), wd, bin(w).count("1"), w, zero if zero else "none", k), file=out)
    # shared tops: index every (states, column) node of every cycle under all rotations of the first cycle of the pair
    N = [cyc[k][3] for _, k in full]; n = len(N)
    def rot(nd, g): return (nd[0][g:] + nd[0][:g], nd[1][g:] + nd[1][:g])
    idx = [{nd: j for j, nd in enumerate(nodes)} for nodes in N]
    share = [[0] * n for _ in range(n)]
    for a in range(n):
        for b in range(a + 1, n):
            best = 0
            for g in range(p):
                for j, nd in enumerate(N[a]):          # lowest level of a that also occurs in b: everything above is then shared
                    r = rot(nd, g)
                    if r in idx[b]: best = max(best, len(N[a]) - j); break
            share[a][b] = share[b][a] = best
    print("shared top columns (best rotation), cycles in the order above", file=out)
    for a in range(n): print(" #%d: %s" % (a + 1, " ".join("%4d" % share[a][b] if a != b else "   ." for b in range(n))), file=out)
    # single-linkage clusters by shared top >= 3 columns
    comp = list(range(n))
    def find(x):
        while comp[x] != x: x = comp[x]
        return x
    for a in range(n):
        for b in range(n):
            if a != b and share[a][b] >= 10: comp[find(a)] = find(b)
    groups = {}
    for a in range(n): groups.setdefault(find(a), []).append(a + 1)
    print("groups sharing at least 10 top columns: %s" % sorted(groups.values()), file=out)
main()
