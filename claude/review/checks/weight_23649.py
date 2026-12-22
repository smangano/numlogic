"""Independent all-length check of the table-reading thread's weight for 23649
(board 2026-12-22 08:10 UTC), written without reading weights.py, plus a
replay of PR 32's two transfer statements.

P(x): scan x low bit first with the machine's table from state 0.  A one
costs 1.  A zero costs 2 in states 0 and 2 and 3 in state 1.  Add 0, 1 or 2
for the state after the top bit.  Claim: P(F(x)) <= P(x) for every x.

All-length check: longest path in a product of (scanner state on x, pricing
state on F(x), phase).  Phase 0 still expects a one in F(x); phase 1 has
guessed that the last one of F(x) has been emitted and dies if another
comes; phase 2 guesses F(x) = 0.  A positive cycle or a positive accepted
total refutes the claim.

Run: python3 -B claude/review/checks/weight_23649.py
"""
import sys
sys.path.insert(0, "claude/machines")
from show import dec, step

NEG = float("-inf")


def make(code, zero_cost, end):
    T = dec(code, 3)
    cost = lambda q, b: 1 if b else zero_cost[q]

    def P(x):
        q = total = 0
        for i in range(x.bit_length()):
            b = x >> i & 1
            total += cost(q, b)
            q = T[q, b][0]
        return total + end[q]

    def moves(node, b, inword):
        """Yield (next node, weight) for reading bit b."""
        q, r, ph, first = node
        q2, o = T[q, b]
        w = -cost(q, b) if inword else 0
        if first:
            yield (q2, r, ph, False), w
            return
        if ph == 0:
            r2 = T[r, o][0]
            w2 = w + cost(r, o)
            yield (q2, r2, 0, False), w2
            if o:
                yield (q2, r2, 1, False), w2 + end[r2]
        elif not o:
            yield (q2, r, ph, False), w

    def decide(flush=8):
        best = {(0, 0, 0, True): 0, (0, 0, 2, True): 0}
        nodes = 3 * 3 * 3 * 2
        for rnd in range(nodes + 2):
            changed = False
            for node, v in list(best.items()):
                for b in (0, 1):
                    for nxt, w in moves(node, b, True):
                        if v + w > best.get(nxt, NEG):
                            best[nxt] = v + w; changed = True
            if not changed:
                break
        else:
            return "positive cycle", len(best)
        # the word ends right after a one is read: recompute those arrivals
        top = {}
        for node, v in best.items():
            for nxt, w in moves(node, 1, True):
                val = v + w - end[nxt[0]]
                top[nxt] = max(top.get(nxt, NEG), val)
        worst = NEG
        layer = top
        for _ in range(flush):
            new = {}
            for node, v in layer.items():
                for nxt, w in moves(node, 0, False):
                    new[nxt] = max(new.get(nxt, NEG), v + w)
            layer = new
        for (q, r, ph, first), v in layer.items():
            if ph in (1, 2):
                worst = max(worst, v)
        return worst, len(best)

    return T, P, decide


def main():
    T, P, decide = make(23649, {0: 2, 1: 3, 2: 2}, {0: 0, 1: 1, 2: 2})
    print("table", {k: T[k] for k in sorted(T)})
    worst, n = decide()
    print("23649 all-length check: largest P(F(x)) - P(x) over positive x = %s (%d product nodes)" % (worst, n))
    N = 18
    mx = max(P(step(T, 3, x)) - P(x) for x in range(1 << N))
    short = sum(P(x) < x.bit_length() for x in range(1 << 14))
    print("brute force below 2^%d: largest change %d; inputs with P below the bit length: %d" % (N, mx, short))
    # controls: perturbed weights must agree with brute force
    import itertools, random
    rng = random.Random(8)
    agree = 0
    cases = 0
    for _ in range(60):
        code = rng.choice([23649, 315, 17262, 321, 9450, 10134])
        z = {q: rng.randint(1, 3) for q in range(3)}
        e = {q: rng.randint(0, 2) for q in range(3)}
        T2, P2, d2 = make(code, z, e)
        w2, _ = d2()
        b2 = max(P2(step(T2, 3, x)) - P2(x) for x in range(1, 1 << 11))
        cases += 1
        agree += (w2 == "positive cycle" and b2 > 0) or (w2 != "positive cycle" and (w2 > 0) == (b2 > 0) and w2 >= b2)
    print("controls: %d of %d random weights agree in sign with brute force below 2^11" % (agree, cases))
    # PR 32 transfers
    A, B, C = dec(2469, 3), dec(14235, 3), dec(10134, 3)
    bad = 0
    for x in range(1 << 13):
        a, b, c2, c4 = x, x, x >> 1, x >> 2
        for t in range(12):
            bad += (a >> 1 != c2) + (b >> 2 != c4)
            a, b, c2, c4 = step(A, 3, a), step(B, 3, b), step(C, 3, c2), step(C, 3, c4)
    print("PR 32 transfers below 2^13 over 12 ticks: mismatches %d" % bad)


if __name__ == "__main__":
    main()
