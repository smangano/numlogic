"""Does a reader see a conserved quantity of the bulk scan besides the cell count?  An exact test.

Bad-cop thread, 24 December 2026.  Run from the repository root:

    python3 -B claude/review/checks/conserved_quantities.py validate         # four scanners with known answers, 3 s
    python3 -B claude/review/checks/conserved_quantities.py 1494 8:lay4      # one reader (window:components, as in dlp.py)
    python3 -B claude/review/checks/conserved_quantities.py 1494 review --pair    # the 17 readers of the 13:57 UTC review, 30 s
    python3 -B claude/review/checks/conserved_quantities.py 1494 review families --pair --quiet   # all 131 readers, 2 min
    python3 -B claude/review/checks/conserved_quantities.py 1494 8:lay4 --sim     # also compare with a direct simulation

--pair looks for two words x and F^t(x) that the reader cannot tell apart at either end, the second one wider.
With "only the cell count" such a pair shows that the reader has no price (see climbing_pair below).
The verdict "only the cell count" does not exclude a price by itself (Codex, board, 24 December 14:06 UTC): on the
Gray-code scanner F(x) = x XOR (x >> 1) the width is a price and the readers in `validate` all get that verdict.
Without --pair the script only reports the conserved quantities (use that on the tables whose orbits grow).

Background (board, 24 December 2026, 13:57 UTC, statements S1 and S2).  A reader sum is

    P(x) = sum over the cells of x of w[reader state below the cell, cell]  (+ an end term),

the reader being a finite automaton that reads x from the low cell: here the reader of price_screen.py, i.e.
the components of ghost-colours/dlp.py together with the window of the last m cells.  On a scanner whose states
all write different outputs for the two inputs, S2 says: if P never increases under the tick (a price), or
never decreases, then on every closed strongly connected part of the product graph

    (reader on x, scanner, reader on F(x)),      one step per input cell,
    edge weight = w[key of the cell read] - w[key of the cell written],

every cycle has weight exactly 0.  The weights with that property form a linear space.  It always contains

    the constants                      (P = lambda * number of cells), and
    psi(next reader state) - psi(reader state)      (these add up to a bounded term).

Call those trivial.  This script computes, for one reader, the dimension of the whole space on each closed part
and compares it with the dimension of the trivial ones.

    equal    =>  the cell count is the only conserved quantity this reader sees.  A price for this reader is then
                 lambda * width + a bounded term on every input that the reader treats as bulk.
    larger   =>  the reader sees a second conserved quantity.  The script prints how many.

Method.  Breadth-first tree in the closed part; each other edge closes one cycle, which gives one linear equation
in the weights (tree path to the tail + the edge - tree path to the head).  These equations span all cycle
equations.  Their rank is computed modulo the prime 67108859 by reduced row echelon elimination.  A rank modulo a
prime never exceeds the rational rank, and the trivial weights satisfy every equation over the integers.  So when
(number of keys) - (rank mod p) equals the rank mod p of the trivial weights, the rational solution space is
exactly the trivial one: that verdict is certified, not sampled.  A verdict "larger" is exact modulo p only.

Nothing here uses a linear program or a sample of inputs.  The option --sim adds an independent check: it runs the
real tick (show.step) on a long random word, finds returns of the product state, and confirms that every loop
found that way is a combination of the equations from the graph.
"""
import random
import sys
import time

import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components

sys.path.insert(0, "claude/review/checks")
sys.path.insert(0, "claude/review/checks/ghost-colours")
sys.path.insert(0, "claude/machines")
import dlp                      # noqa: E402  (reader components only)
from show import dec, step      # noqa: E402

P = 67108859                    # largest prime below 2^26: products of two residues summed 2000 times fit in int64
assert all(P % d for d in range(2, 8200))


class Echelon:
    """Reduced row echelon basis modulo P."""

    def __init__(self, K):
        self.K = K
        self.rows = np.zeros((min(K, 64), K), dtype=np.int64)
        self.piv = []

    def reduce(self, v):
        v = v % P
        if self.piv:
            coef = v[self.piv]
            nz = np.nonzero(coef)[0]
            if len(nz):
                assert len(nz) < 2000
                v = (v - coef[nz] @ self.rows[nz]) % P
        return v

    def add(self, v):
        """Insert v if it is independent.  Returns True if the rank grew."""
        v = self.reduce(v)
        nzc = np.nonzero(v)[0]
        if len(nzc) == 0:
            return False
        c = int(nzc[0])
        v = (v * pow(int(v[c]), P - 2, P)) % P
        n = len(self.piv)
        if n:
            col = self.rows[:n, c].copy()
            nz = np.nonzero(col)[0]
            if len(nz):
                self.rows[nz] = (self.rows[nz] - np.outer(col[nz], v)) % P
        if n == len(self.rows):
            self.rows = np.vstack([self.rows, np.zeros((min(self.K, 2 * n) - n + 1, self.K), dtype=np.int64)])
        self.rows[n] = v
        self.piv.append(c)
        return True

    @property
    def rank(self):
        return len(self.piv)


def reader_tables(m, low):
    """Reader of price_screen.py as integer tables.  State = (window of the last m-1 cells, components)."""
    d0, dstep = dlp.reader(low, 0)
    init = ("^" * (m - 1), d0)
    ids = {init: 0}
    order = [init]
    rstep = []
    i = 0
    while i < len(order):
        inw, d = order[i]
        i += 1
        row = []
        for ch in ".1":
            v = ((inw + ch)[1:] if m > 1 else "", dstep(d, ch))
            if v not in ids:
                ids[v] = len(order)
                order.append(v)
            row.append(ids[v])
        rstep.append(row)
    return rstep, order           # the key of (state r, bit b) is 2 r + b


def product_graph(T, rstep, start=0):
    """States after i >= 1 input cells: (reader on x, scanner, reader on F(x)).  F(x) lags x by one cell."""
    R = len(rstep)
    code = lambda rin, q, rout: (rin * 3 + q) * R + rout        # noqa: E731
    index, order = {}, []
    for b in (0, 1):
        c = code(rstep[0][b], T[(start, b)][0], 0)
        if c not in index:
            index[c] = len(order)
            order.append(c)
    succ, kin, kout = [], [], []
    i = 0
    while i < len(order):
        c = order[i]
        i += 1
        rout = c % R
        rin, q = divmod(c // R, 3)
        s2, ki, ko = [], [], []
        for b in (0, 1):
            q2, o = T[(q, b)]
            c2 = code(rstep[rin][b], q2, rstep[rout][o])
            if c2 not in index:
                index[c2] = len(order)
                order.append(c2)
            s2.append(index[c2])
            ki.append(2 * rin + b)
            ko.append(2 * rout + o)
        succ.append(s2)
        kin.append(ki)
        kout.append(ko)
    return np.array(succ), np.array(kin), np.array(kout), index


def closed_parts(succ):
    n = len(succ)
    src = np.repeat(np.arange(n), 2)
    A = csr_matrix((np.ones(2 * n, dtype=np.int8), (src, succ.ravel())), shape=(n, n))
    ncomp, lab = connected_components(A, directed=True, connection="strong")
    leaves = np.zeros(ncomp, dtype=bool)
    leaves[lab[src][lab[src] != lab[succ.ravel()]]] = True
    return [np.nonzero(lab == c)[0] for c in range(ncomp) if not leaves[c]]


def analyse_part(nodes, succ, kin, kout, rstep, rng, verbose=True):
    """Dimension of the cycle-free weights on one closed part, and of the trivial ones."""
    inside = set(int(v) for v in nodes)
    keys = sorted(set(kin[nodes].ravel().tolist()) | set(kout[nodes].ravel().tolist()))
    col = {k: j for j, k in enumerate(keys)}
    K = len(keys)
    # trivial weights: constants and reader coboundaries
    triv = Echelon(K)
    triv.add(np.ones(K, dtype=np.int64))
    cob = {}
    for k in keys:
        r, b = divmod(k, 2)
        cob.setdefault(rstep[r][b], np.zeros(K, dtype=np.int64))[col[k]] += 1
        cob.setdefault(r, np.zeros(K, dtype=np.int64))[col[k]] -= 1
    for v in cob.values():
        triv.add(v)
    tau = triv.rank
    # breadth-first tree
    root = int(nodes[0])
    parent = {root: (None, None)}
    depth = {root: 0}
    todo = [root]
    i = 0
    while i < len(todo):
        u = todo[i]
        i += 1
        for b in (0, 1):
            v = int(succ[u, b])
            assert v in inside
            if v not in parent:
                parent[v] = (u, b)
                depth[v] = depth[u] + 1
                todo.append(v)
    assert len(parent) == len(nodes)
    others = [(u, b) for u in todo for b in (0, 1) if parent[int(succ[u, b])] != (u, b)]
    rng.shuffle(others)

    def edge(vec, u, b, sign):
        vec[col[int(kin[u, b])]] += sign
        vec[col[int(kout[u, b])]] -= sign

    def row(u, b):
        vec = np.zeros(K, dtype=np.int64)
        edge(vec, u, b, 1)
        a, c = u, int(succ[u, b])
        while a != c:                       # climb to the lowest common ancestor
            if depth[a] >= depth[c]:
                pa, pb = parent[a]
                edge(vec, pa, pb, 1)
                a = pa
            else:
                pc, pb = parent[c]
                edge(vec, pc, pb, -1)
                c = pc
        return vec

    ech = Echelon(K)
    target = K - tau
    used = 0
    ones = np.ones(K, dtype=np.int64)
    for (u, b) in others:
        if ech.rank == target:
            break
        vec = row(u, b)
        assert int(vec @ ones) == 0
        ech.add(vec)
        used += 1
    assert ech.rank <= target, "the trivial weights do not satisfy an equation: the graph is wrong"
    if verbose:
        print(f"      closed part of {len(nodes)} states (tree depth {max(depth.values())}): {K} keys, trivial dimension {tau}, "
              f"rank {ech.rank} after {used} of {len(others)} equations, solution space {K - ech.rank}", flush=True)
    return K, tau, ech, col


def test_reader(T, m, low, label, sim_code=None, verbose=True, pair=False, pair_blocks=400):
    t0 = time.time()
    rstep, order = reader_tables(m, low)
    succ, kin, kout, index = product_graph(T, rstep)
    parts = closed_parts(succ)
    rng = random.Random(20261224)
    print(f"{label} window {m} reader [{low}]: {len(rstep)} reader states, {len(succ)} product states, "
          f"{len(parts)} closed part{'s' if len(parts) != 1 else ''}", flush=True)
    extra = 0
    results = []
    for nodes in parts:
        K, tau, ech, col = analyse_part(nodes, succ, kin, kout, rstep, rng, verbose)
        extra += K - ech.rank - tau
        results.append((nodes, K, tau, ech, col))
    verdict = "only the cell count" if extra == 0 else f"{extra} more conserved quantit{'y' if extra == 1 else 'ies'} (modulo p)"
    print(f"   => {verdict}   ({time.time() - t0:.0f}s)", flush=True)
    if sim_code is not None:
        simulate(sim_code, T, m, low, rstep, order, index, results)
    found = None
    if pair and extra == 0:
        if len(results) != 1:
            print("   pair: not searched (more than one closed part)", flush=True)
            return extra, found
        col = results[0][4]
        inplay = {k // 2 for k in col}
        # what the telescoping in climbing_pair needs: once the reader is in the closed part it stays there,
        # and both keys of each of its states there are keys of the closed part
        assert all(rstep[r][b] in inplay and 2 * r + b in col for r in inplay for b in (0, 1))
        states, longest = startup_shape(rstep, inplay)
        print(f"   start-up: {states} reader states outside the closed part, "
              + (f"left for good after at most {longest} cells" if longest is not None else "with a loop among them"), flush=True)
        found = climbing_pair(T, m, low, rstep, order, inplay, nblocks=pair_blocks)
        return extra, (found, longest)
    return extra, found


def startup_shape(rstep, inplay):
    """Reader states outside the closed part: how many, and the longest run of cells among them (None if they loop).

    When there is no loop, every word longer than that run is read as bulk from there on, so a price for a reader
    that sees only the cell count is lambda * width + a bounded term on every such word, with no exception.
    """
    seen, todo = {0} - inplay, [0] if 0 not in inplay else []
    while todo:
        r = todo.pop()
        for b in (0, 1):
            v = rstep[r][b]
            if v not in inplay and v not in seen:
                seen.add(v)
                todo.append(v)
    indeg = {r: 0 for r in seen}
    for r in seen:
        for b in (0, 1):
            if rstep[r][b] in seen:
                indeg[rstep[r][b]] += 1
    longest = {r: 1 for r in seen}                  # cells read from the first visit of r until the start-up is left
    ready = [r for r in seen if indeg[r] == 0]
    done = 0
    order_ = []
    while ready:
        r = ready.pop()
        order_.append(r)
        done += 1
        for b in (0, 1):
            v = rstep[r][b]
            if v in seen:
                indeg[v] -= 1
                if indeg[v] == 0:
                    ready.append(v)
    if done < len(seen):
        return len(seen), None
    for r in reversed(order_):
        longest[r] = 1 + max([longest[rstep[r][b]] for b in (0, 1) if rstep[r][b] in seen], default=0)
    return len(seen), (longest[0] if 0 in seen else 0)


WITNESS = 4496667               # the 23-cell block of SmallMachineWidthAudit.copy_obstruction


def climbing_pair(T, m, low, rstep, order, inplay, pad=420, ticks=300, nblocks=400):
    """Two words x and F^t(x) that the reader cannot tell apart at either end, the second one wider.

    If the cell count is the only conserved quantity the reader sees, the weights of a price are
    lambda + psi(next state) - psi(state) on every key of the closed part, with lambda >= 1 by condition (2)
    (price >= width - H on arbitrarily long words).  Call the cells read before the reader enters the closed part
    the start-up.  Summing along a word telescopes:

        P(x) = (weights of the start-up keys) + lambda * (cells after the start-up)
               + psi(end state) - psi(state after the start-up) + (end weight of the end state).

    So for two words with the same start-up keys and the same end state,
    P(second) - P(first) = lambda * (width of the second - width of the first).  If the second word is a later
    iterate of the first and is wider, P has increased along an orbit, against condition (1): this reader has no
    price.  The words are taken from the orbit of B * 2^pad for a block B; the zeros keep the low end, and with it
    the start-up, the same from tick to tick (on 14031 the low end alternates between two forms).
    """
    t0 = time.time()
    rng = random.Random(1)
    blocks = [WITNESS] + [rng.getrandbits(rng.randrange(16, 40)) | 1 for _ in range(nblocks)]
    for tries, B in enumerate(blocks, 1):
        x = B << pad
        best = {}
        for t in range(ticks + 1):
            r, i, head = 0, 0, []
            n = x.bit_length()
            while r not in inplay and i < n:        # start-up keys
                b = (x >> i) & 1
                head.append(2 * r + b)
                r = rstep[r][b]
                i += 1
            if r in inplay:                         # otherwise the reader never reaches the closed part: no statement
                z = x >> i
                for _ in range(n - i):
                    r = rstep[r][z & 1]
                    z >>= 1
                cls = (tuple(head), r)
                if cls in best and best[cls][1] < n:
                    t1, n1, x1 = best[cls]
                    check_pair(T, m, low, rstep, order, inplay, x1, x, t - t1)
                    print(f"   pair: block {B}, padded with {pad} zeros: tick {t1} (width {n1}) and tick {t} (width {n}) have the same "
                          f"{len(head)} start-up keys and the same end state, and the later word is {n - n1} wider   "
                          f"(block {tries}, {time.time() - t0:.0f}s)", flush=True)
                    return B, t1, t
                if cls not in best or best[cls][1] > n:
                    best[cls] = (t, n, x)
            x = step(T, 3, x)
    print("   pair: none found", flush=True)
    return None


def check_pair(T, m, low, rstep, order, inplay, x1, x2, gap):
    """Independent check of a pair with ten random weight vectors of the trivial form, through price_screen.terms."""
    import price_screen
    y = x1
    for _ in range(gap):
        y = step(T, 3, y)
    assert y == x2 and x2.bit_length() > x1.bit_length()
    d0, dstep = dlp.reader(low, 0)
    ids = {s: i for i, s in enumerate(order)}
    rng = random.Random(5)
    for _ in range(10):
        lam = rng.randrange(1, 9)
        psi = {r: rng.randrange(-50, 50) for r in inplay}
        other = {}

        def weight(key):
            d, win = key
            r = ids[(win[:-1], d)]
            if win[-1] == "$" or r not in inplay:
                return other.setdefault(key, rng.randrange(-50, 50))        # end weights and start-up weights are free
            return lam + psi[rstep[r][win[-1] == "1"]] - psi[r]
        p1 = sum(c * weight(k) for k, c in sorted(price_screen.terms(x1, m, d0, dstep).items()))
        p2 = sum(c * weight(k) for k, c in sorted(price_screen.terms(x2, m, d0, dstep).items()))
        assert p2 - p1 == lam * (x2.bit_length() - x1.bit_length()) > 0


def simulate(code, T, m, low, rstep, order, index, results, cells=60000, skip=2000):
    """Independent check with the real tick: loops of the product state along one long random word."""
    rng = random.Random(7)
    x = rng.getrandbits(cells) | (1 << (cells - 1))
    y = step(T, 3, x)
    d0, dstep = dlp.reader(low, 0)
    ids = {s: i for i, s in enumerate(order)}
    R = len(rstep)

    def keys_of(z, n):
        out, states = [], []
        inw, d = "^" * (m - 1), d0
        for i in range(n):
            ch = "1" if (z >> i) & 1 else "."
            r = ids[(inw, d)]
            states.append(r)
            out.append(2 * r + (ch == "1"))
            d = dstep(d, ch)
            inw = (inw + ch)[1:] if m > 1 else ""
        states.append(ids[(inw, d)])
        return out, states
    n = cells - 8
    kx, sx = keys_of(x, n)
    ky, sy = keys_of(y, n - 1)
    q, qs = 0, []
    for i in range(n):
        q = T[(q, (x >> i) & 1)][0]
        qs.append(q)
    part_of = {}
    for j, (nodes, K, tau, ech, col) in enumerate(results):
        for v in nodes:
            part_of[int(v)] = j
    first, loops, bad, outside = {}, 0, 0, 0
    # product state after i cells of x (i >= 1): reader on x after i cells, scanner after i cells, reader on F(x) after i-1 cells
    for i in range(skip, n):
        c = (sx[i] * 3 + qs[i - 1]) * R + sy[i - 1]
        if c not in index:
            bad += 1
            continue
        node = index[c]
        if node not in part_of:
            outside += 1
            continue
        if c in first:
            i0 = first[c]
            nodes, K, tau, ech, col = results[part_of[node]]
            vec = np.zeros(K, dtype=np.int64)
            for t in range(i0, i):
                vec[col[kx[t]]] += 1
                vec[col[ky[t - 1]]] -= 1
            if ech.reduce(vec).any():       # every loop must be a combination of the graph's equations
                bad += 1
            loops += 1
        first[c] = i
        if loops >= 3000:
            break
    print(f"   simulation with show.step on a random word of {cells} cells: {loops} loops of the product state, "
          f"{bad} not explained by the graph equations, {outside} positions outside the closed parts", flush=True)
    assert bad == 0 and outside == 0 and loops > 100


REVIEW = ["3:lay1", "3:run4+lay4", "6:run4+lay1", "5:lay4", "6:lay4", "7:lay3", "8:lay2", "6:run4+lay4", "6:clock3+lay4",
          "7:lay5", "8:lay4", "8:run4+lay4", "7:clock3+run4+lay3", "9:lay3", "10:lay2", "6:lay8", "8:lay6"]
COMPONENTS = ["ones2", "ones3", "ones5", "zeros2", "zeros3", "clock2", "clock3", "clock4", "clock5", "clock6", "run2", "run3",
              "run5", "run8", "zrun2", "zrun3", "zrun5", "zrun8", "prun2", "prun3", "prun4"]
FAMILIES = ([f"{m}:-" for m in range(1, 13)]                                                # the window alone, up to 12 cells
            + [f"{m}:lay{k}" for k in (1, 2, 3, 4, 5, 6, 8, 10, 12) for m in (1, 2, 4)]       # up to 12 scanner layers
            + [f"{m}:{c}" for c in COMPONENTS for m in (1, 4)] + [f"3:{c}+lay2" for c in COMPONENTS]
            + ["3:ones2+zeros2", "3:ones3+clock3", "3:run4+zrun4", "3:run4+zrun4+lay2", "4:clock2+run3+lay3",
               "5:ones2+lay3", "5:zeros2+lay3", "4:ones3+zeros3+lay1", "2:ones2+zeros2+clock2+run2+zrun2", "3:clock4+lay4",
               "2:ones3+lay5", "4:zrun4+lay4", "3:run3+zrun3+clock2+lay1"])
LIMIT = 4200                    # reader states; above that the elimination takes more than a few minutes


def validate():
    """Scanners where the answer is known."""
    # 1. A scanner that copies its input: F(x) = x / 2, so every window count is conserved in the bulk.
    copy = {(q, b): (q, b) for q in range(3) for b in range(2)}
    dlp.TAB.clear()
    dlp.TAB.update(copy)
    e, _ = test_reader(copy, 4, "run4", "copy scanner,")
    assert e > 0
    # 2. A scanner that complements its input: counts that do not tell a window from its complement are conserved.
    flip = {(q, b): (q, 1 - b) for q in range(3) for b in range(2)}
    dlp.TAB.clear()
    dlp.TAB.update(flip)
    e, _ = test_reader(flip, 4, "clock2", "complement scanner,")
    assert e > 0
    # 3. The same complement scanner with a reader that only counts ones: the number of ones is not conserved.
    e, _ = test_reader(flip, 1, "ones3", "complement scanner,")
    assert e == 0
    # 4. The Gray-code scanner: F(x) = x XOR (x >> 1).  It keeps every bit and keeps the width, so the width itself
    #    is a price.  The readers below see only the cell count, and no climbing pair exists.  So the verdict
    #    "only the cell count" does not by itself exclude a price: the climbing pair is what excludes it.
    gray = {(0, 0): (0, 0), (0, 1): (1, 1), (1, 0): (0, 1), (1, 1): (1, 0), (2, 0): (0, 0), (2, 1): (1, 1)}
    assert all(step(gray, 3, x) == x ^ (x >> 1) and step(gray, 3, x).bit_length() == x.bit_length() for x in range(1 << 14))
    dlp.TAB.clear()
    dlp.TAB.update(gray)
    for m, low in ((3, "-"), (5, "-"), (4, "run3"), (3, "clock2"), (3, "lay2")):
        e, found = test_reader(gray, m, low, "Gray-code scanner,", pair=True, pair_blocks=12)
        assert e == 0 and found[0] is None
    print("validate: four known cases as expected")


def main():
    args = sys.argv[1:]
    if args[0] == "validate":
        validate()
        return
    code = int(args[0])
    T = dec(code, 3)
    dlp.use_code(code)
    assert all(dlp.TAB[k] == T[k] for k in T)
    keeps = all(T[(q, 0)][1] != T[(q, 1)][1] for q in range(3))
    print(f"code {code}: {'every state writes different outputs for the two inputs' if keeps else 'NOT a bit-keeping table: S2 does not apply'}")
    sim = "--sim" in args
    pair = "--pair" in args
    quiet = "--quiet" in args
    specs = []
    for a in args[1:]:
        if not a.startswith("--"):
            specs += {"review": REVIEW, "families": FAMILIES}.get(a, [a])
    tested, total, pairs, largest, skipped, startups, tables = 0, 0, 0, 0, [], [], {}
    for spec in specs:
        m, low = spec.split(":")
        table = tuple(map(tuple, reader_tables(int(m), low)[0]))
        states = len(table)
        if states > LIMIT:
            skipped.append(spec)
            continue
        if table in tables:             # the same reader under another name (Codex, board, 24 December 15:11 UTC)
            print(f"code {code} reader {spec}: same table as {tables[table]}, not counted", flush=True)
            continue
        tables[table] = spec
        e, found = test_reader(T, int(m), low, f"code {code}", sim_code=code if sim else None, verbose=not quiet, pair=pair)
        tested += 1
        total += e
        largest = max(largest, states)
        if found is not None:
            pairs += found[0] is not None
            startups.append(found[1])
    print(f"code {code}: {tested} distinct readers tested (largest {largest} states), total extra dimension {total}"
          + (f", climbing pair found for {pairs}" if pair else "")
          + (f", start-up without a loop for {sum(v is not None for v in startups)} (longest {max([v for v in startups if v is not None], default=0)} cells)"
             if pair else "")
          + (f", skipped as too large: {skipped}" if skipped else ""))


if __name__ == "__main__":
    main()
