"""Necessary equations on the pair and sufficient loop conditions on a control.

Run python3.14 -B experiments/CountdownBlockProbe.py with z3-solver.
"""
import z3 as z

from CheckCountdownBlocks import CONTROL, check_loops, dec, direct_probes, verify_weight

ZERO = z.BoolVal(False)


def raw(table, state, bits):
    """One-hot circuit for one scan, without dropping or flushing anything."""
    out = []
    for bit in bits:
        choices = [(z.And(state[q], bit if b else z.Not(bit)), nxt, emit)
                   for (q, b), (nxt, emit) in table.items()]
        state = [z.Or([x for x, r, _ in choices if r == j]) for j in range(len(state))]
        out.append(z.Or([x for x, _, c in choices if c]))
    return state, out


def image(table, d, bits):
    """Low bit first. Each tick drops the first output and keeps the whole tail."""
    for _ in range(d):
        state = [z.BoolVal(q == 0) for q in range(len(table) // 2)]
        _, out = raw(table, state, bits + [ZERO, ZERO])
        bits = out[1:]
    return bits


def equal(x, y):
    if len(x) < len(y):
        raise ValueError("Insufficient wires")
    return z.And([a == b for a, b in zip(x, y + [ZERO] * (len(x) - len(y)))])


def probe(table, d):
    # Two extra zero wires suffice at every tick for these tables.
    for q in range(len(table) // 2):
        for _ in range(2):
            q = table[q, 0][0]
        seen = set()
        while q not in seen:
            seen.add(q)
            q, bit = table[q, 0]
            if bit:
                raise ValueError("Nonzero output beyond the two extra wires")

    v = [z.Bool(f"v{i}") for i in range(2*d)]
    g = image(table, d, v)
    u, high = g[:d], g[d:]  # U must retain all d bits, even high zeros.
    solver = z.Tactic("sat").solver()
    solver.add(v[-1], z.Or(high))
    sat = [solver.check()]
    solver.add(equal(image(table, d, v*2), u + v + high))
    sat.append(solver.check())
    # The size of the nonzero high part is the real block length of Z.
    if sat[-1] == z.sat:
        cases = []
        for e in range(1, len(high)+1):
            h = high[:e]
            cases.append(z.And(h[-1], equal(high, h),
                               equal(image(table, d, u + v + h), u*2 + h*2)))
        solver.add(z.Or(cases))
        sat.append(solver.check())

    sets = direct_probes(table, d)
    if sat != [z.sat if xs else z.unsat for xs in sets[:len(sat)]]:
        raise ValueError("SAT and direct ticks disagree")
    return sat, list(map(len, sets))


def synthesize(table, e):
    """Sufficient single-tick certificate. Only the block lengths are supplied."""
    n = len(table) // 2
    start = [z.BoolVal(q == 0) for q in range(n)]
    words = [[z.Bool(f"{name}{i}") for i in range(length)]
             for name, length in zip("UVYZ", [1, 2, e, e])]
    u, v, y, h = words
    solver = z.Tactic("sat").solver()
    solver.add(v[-1], h[-1])

    def edge(state, block, wanted):
        dest, out = raw(table, state, block)
        solver.add(equal(out, wanted))
        return dest

    def loop(state, block):
        solver.add(equal(edge(state, block, block), state))

    # The first n zero transitions from a state include every output
    # of its eventual zero-input loop. Check n *after* the desired tail.
    loop(start, u)
    p = edge(start, v, u*2)
    loop(p, v)
    loop(p, h)
    edge(p, [ZERO]*(e+n), h + [ZERO]*n)
    loop(start, y)
    q = edge(start, h, y)
    r = edge(q, h, h)
    loop(r, h)
    edge(r, [ZERO]*n, [ZERO]*n)
    status = solver.check()
    if status == z.unsat:
        return None
    if status != z.sat:
        raise RuntimeError(solver.reason_unknown())
    model = solver.model()
    return tuple("".join("1" if z.is_true(model.eval(b, model_completion=True)) else "0"
                         for b in word) for word in words)


if __name__ == "__main__":
    for name, table, d in [(13815, dec(13815, 3), 3), (40374, dec(40374, 3), 2)]:
        print(name, probe(table, d))
    verify_weight(CONTROL)
    for e in (1, 2):
        witness = synthesize(CONTROL, e)
        print("control", e, witness)
        if witness:
            check_loops(CONTROL, *witness)
            break
    else:
        raise RuntimeError("Expected a control certificate")
