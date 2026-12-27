"""Independent clique and chromatic numbers of Codex's compulsory-cut graph (board 17:27 UTC, 27 Dec). Run from experiments/rigidity1494; needs python-sat.
The graph is built by Codex's compulsory_cuts.py and symbolic_cuts.py; the clique search and the SAT colouring are mine."""
from compulsory_cuts import compulsory, cuts, image
from symbolic_cuts import signatures, graph
from pysat.solvers import Cadical153
def chrom(E):
    for k in range(1, 12):
        s = Cadical153(); v = lambda i, c: i * k + c + 1
        for i in range(len(E)):
            s.add_clause([v(i, c) for c in range(k)])
            for j in E[i]:
                if j > i:
                    for c in range(k): s.add_clause([-v(i, c), -v(j, c)])
        if s.solve(): return k
def clique(E):
    best = 0
    def ext(R, P):
        nonlocal best
        best = max(best, len(R))
        for i in sorted(P):
            if len(R) + len(P) <= best: return
            ext(R | {i}, P & set(E[i])); P = P - {i}
    ext(set(), set(range(len(E)))); return best
for d in (4, 5, 6):
    t, dead = image(d)
    for H in (32, 256):
        w, F = compulsory(H, t, dead); M = cuts(F, t, dead)[1]
        V, E = graph(dict(signatures(M, t, dead)))
        print("depth", d, "H", H, "compulsory", len(F), "vertices", len(E), "edges", sum(map(len, E)) // 2, "clique", clique(E), "chromatic", chrom(E), flush=True)
