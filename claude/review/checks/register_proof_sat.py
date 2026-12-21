"""Independent search for a "width plus register charge" proof (board 2026-12-21 07:10 UTC).

Template, with unit letter prices: score(x) = width(x) + R(q, b). The word of x is read
low bit first; q is the scanner state after the word; b is a register with NB values that
starts at 0 and is updated by b <- D[q_before][b][bit]. Requirement: score(F x) <= score(x)
for every positive x. Unknowns: the table D and the real charges R.

Encoding: one pass reads x, the scanner emits F(x) one bit late, and a second copy of the
scanner and register reads the emitted bits. A node holds both copies, the second copy's
state at its last emitted 1 (the end of the word of F x so far) and the count t of zeros
emitted since. Reachability depends on D, so each edge is guarded by the D entries it uses.
The comparison is imposed at every reachable node whose last input bit was 1, after the
flush. Comparisons with t above CAP are dropped, which only weakens the constraints, so
UNSAT here means no such proof exists.

Written without reading experiments/SmallMachineRefinement.py. Needs z3-solver.
Run: python3 -B claude/review/checks/register_proof_sat.py
"""
import os, sys, random, itertools, time

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "..", "machines"))
from show import dec, step

CAP = 6


def quiet_set(T):
    out = set()
    for q in range(3):
        t = q; ok = True
        for _ in range(6):
            ok &= T[t, 0][1] == 0; t = T[t, 0][0]
        if ok: out.add(q)
    return out


def flush_bits(T, s, QUIET):
    bits = []
    while s not in QUIET:
        s, o = T[s, 0][0], T[s, 0][1]
        bits.append(o)
    return bits


class Problem:
    """Nodes are (s, bx, disc, qy, by, qc, bc, t, last)."""

    def __init__(self, code, NB):
        self.T = dec(code, 3); self.NB = NB; self.QUIET = quiet_set(self.T)
        self.start = (0, 0, 0, 0, 0, 0, 0, 0, 0)

    def edges(self, n):
        """Yield (guards, node): guards is a dict {(q, b, bit): value} on D."""
        T = self.T
        s, bx, disc, qy, by, qc, bc, t, last = n
        for d in (0, 1):
            ns, o = T[s, d]
            for v1 in range(self.NB):
                g = {(s, bx, d): v1}
                if not disc:
                    yield g, (ns, v1, 1, qy, by, qc, bc, t, d)
                    continue
                for v2 in range(self.NB):
                    if (qy, by, o) in g and g[(qy, by, o)] != v2: continue
                    g2 = dict(g); g2[(qy, by, o)] = v2
                    nqy = T[qy, o][0]
                    if o: yield g2, (ns, v1, 1, nqy, v2, nqy, v2, 0, d)
                    else: yield g2, (ns, v1, 1, nqy, v2, qc, bc, min(t + 1, CAP + 1), d)

    def nodes(self):
        seen = {self.start}; todo = [self.start]
        while todo:
            n = todo.pop()
            for _, m in self.edges(n):
                if m not in seen: seen.add(m); todo.append(m)
        return seen

    def solve(self, timeout_ms=600000, bits=False):
        """bits=False: real charges. bits=True: bit-vectors, with integer charges in 0..3*NB*2.

        The integer range is justified for a fixed table D: the comparisons are difference
        constraints with integer weights of at most 2, so a feasible system has an integer
        solution given by longest paths, which use at most 3*NB - 1 edges.
        """
        import z3
        NB = self.NB; T = self.T
        if bits:
            D = {(q, b, d): z3.BitVec("D_%d_%d_%d" % (q, b, d), 8) for q in range(3) for b in range(NB) for d in (0, 1)}
            R = {(q, b): z3.BitVec("R_%d_%d" % (q, b), 8) for q in range(3) for b in range(NB)}
            S = z3.SolverFor("QF_BV"); S.set("timeout", timeout_ms)
            for v in R.values(): S.add(v >= 0, v <= 6 * NB)
            S.add(D[0, 0, 0] <= 1, D[0, 0, 1] <= 2)   # register values named in order of first use
        else:
            D = {(q, b, d): z3.Int("D_%d_%d_%d" % (q, b, d)) for q in range(3) for b in range(NB) for d in (0, 1)}
            R = {(q, b): z3.Real("R_%d_%d" % (q, b)) for q in range(3) for b in range(NB)}
            S = z3.Solver(); S.set("timeout", timeout_ms)
        for v in D.values(): S.add(v >= 0, v < NB)
        nodes = sorted(self.nodes())
        reach = {n: z3.Bool("r_%d" % i) for i, n in enumerate(nodes)}
        S.add(reach[self.start])

        def symD(q, b, d):          # b may be a z3 expression
            e = D[q, NB - 1, d]
            for k in range(NB - 2, -1, -1): e = z3.If(b == k, D[q, k, d], e)
            return e

        def symR(q, b):
            e = R[q, NB - 1]
            for k in range(NB - 2, -1, -1): e = z3.If(b == k, R[q, k], e)
            return e

        terminals = 0
        for n in nodes:
            for g, m in self.edges(n):
                S.add(z3.Implies(z3.And(reach[n], *[D[k] == v for k, v in g.items()]), reach[m]))
            s, bx, disc, qy, by, qc, bc, t, last = n
            if not last: continue
            by_e, bc_e = z3.IntVal(by), z3.IntVal(bc); f = 0
            for o in flush_bits(T, s, self.QUIET):
                f += 1
                by_e = symD(qy, by_e, o); qy = T[qy, o][0]
                if o: qc, bc_e, t = qy, by_e, 0
                else: t += 1
            if t > CAP: continue
            terminals += 1
            # width(F x) - width(x) = (emitted bits) - t - n = f - 1 - t
            S.add(z3.Implies(reach[n], (f - 1 - t) + symR(qc, bc_e) <= R[s, bx]))
        r = S.check()
        model = None
        if r == z3.sat:
            M = S.model()
            val = lambda v: M.eval(v, model_completion=True)
            model = ({k: val(v).as_long() for k, v in D.items()},
                     {k: (val(v).as_signed_long() if bits else float(val(v).as_fraction())) for k, v in R.items()})
        return str(r), len(nodes), terminals, model


def score(T, x, Dt, Rt):
    q = 0; b = 0; w = x.bit_length()
    while x:
        d = x & 1; b = Dt[q, b, d]; q = T[q, d][0]; x >>= 1
    return w + Rt[q, b]


def brute(code, Dt, Rt, N=14):
    T = dec(code, 3)
    return sum(1 for x in range(1, 1 << N) if score(T, step(T, 3, x), Dt, Rt) > score(T, x, Dt, Rt) + 1e-9)


def differential(code, NB, trials=40, N=11, seed=1):
    """Random tables D and charges R: does a fixed-(D, R) run of the encoding agree with brute force?"""
    import z3
    rng = random.Random(seed); P = Problem(code, NB); T = P.T; agree = 0; both = [0, 0]
    for _ in range(trials):
        Dt = {(q, b, d): rng.randrange(NB) for q in range(3) for b in range(NB) for d in (0, 1)}
        Rt = {(q, b): rng.choice((0, 1, 2, 3, 4)) for q in range(3) for b in range(NB)}
        # concrete walk of the encoding
        seen = {P.start}; todo = [P.start]; ok = True
        while todo:
            n = todo.pop()
            for g, m in P.edges(n):
                if all(Dt[k] == v for k, v in g.items()) and m not in seen: seen.add(m); todo.append(m)
        for n in seen:
            s, bx, disc, qy, by, qc, bc, t, last = n
            if not last: continue
            f = 0
            for o in flush_bits(T, s, P.QUIET):
                f += 1; by = Dt[qy, by, o]; qy = T[qy, o][0]
                if o: qc, bc, t = qy, by, 0
                else: t += 1
            if t <= CAP and (f - 1 - t) + Rt[qc, bc] > Rt[s, bx]: ok = False
        truth = brute(code, Dt, Rt, N) == 0
        agree += ok == truth; both[truth] += 1
    return agree, trials, both


def main():
    runs = ((9825, 1, False), (9825, 2, False), (25785, 4, False), (10134, 2, False),
            (9825, 2, True), (25785, 4, True), (10134, 3, True), (10134, 4, True))
    for code, NB, bits in runs:
        t0 = time.time()
        r, nn, nt, model = Problem(code, NB).solve(bits=bits)
        line = "%6d with %d register values, %s: %s  (%d nodes, %d comparisons, %.0f s)" % (
            code, NB, "bit-vectors" if bits else "reals", r, nn, nt, time.time() - t0)
        if model: line += "  brute-force violations below 2^14: %d" % brute(code, *model)
        print(line, flush=True)
    for code, NB in ((9825, 2), (10134, 4)):
        print("differential test on %d, %d values (agree, trials, [fail, pass] truths):" % (code, NB), differential(code, NB), flush=True)


if __name__ == "__main__":
    main()
