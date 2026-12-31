"""Additional counterexample search over structured ranges of starts.

No graph expansion. Compile m ticks to a Boolean circuit plus weighted
thresholds. Never treat a timeout or a finite UNSAT as an all-input proof.
"""
from . import scanner


def challenge(table, dest, pay, fee, n, *, m=8, timeout=30000):
    import z3
    solver = z3.SolverFor('QF_FD')
    solver.set(timeout=timeout)
    false, true = z3.BoolVal(False), z3.BoolVal(True)

    def wire(term):
        v = z3.FreshBool()
        solver.add(v == term)
        return v

    def edges(qs, b):
        return [wire(z3.And(q, b if j else z3.Not(b))) for q in qs for j in (0, 1)]

    def move(size, ds, active):
        return [wire(z3.Or([v for v, d in zip(active, ds) if d == q])) for q in range(size)]

    def tick(bs):
        q, out = [true, false, false], []
        ds = [a for a, _ in table]
        for b in [*bs, false, false]:
            active = edges(q, b)
            q = move(3, ds, active)
            out.append(wire(z3.Or([e for e, (_, bit) in zip(active, table) if bit])))
        return out[1:]

    def charges(bs):
        used = [false]
        for b in reversed(bs):
            used.append(wire(z3.Or(used[-1], b)))
        score = [(z3.Not(used[-1]), fee[0])]
        q = [true]+[false]*(len(fee)-1)
        for j, b in enumerate(bs):
            active = edges(q, b)
            q = move(len(fee), dest, active)
            last = wire(z3.And(used[-1-j], z3.Not(used[-2-j])))
            score.extend((wire(z3.And(v, used[-1-j])), cost) for v, cost in zip(active, pay))
            score.extend((wire(z3.And(v, last)), cost) for v, cost in zip(q, fee) if cost)
        return [(v,w) for v,w in score if w]

    bits = [z3.FreshBool() for _ in range(n)]
    v = bits
    scores = [charges(v)]
    for _ in range(m):
        v = tick(v)
        scores.append(charges(v))
    for previous in scores[:-1]:
        solver.add(z3.PbGe(scores[-1]+[(z3.Not(e), w) for e,w in previous],
                           1+sum(w for _,w in previous)))
    status = solver.check()
    if status != z3.sat:
        return str(status), None
    model = solver.model()
    x = sum((1 << i) for i, b in enumerate(bits) if z3.is_true(model[b]))
    values = scanner.orbit(table, x, m)

    def cost(x):
        q = p = 0
        while x:
            edge = 2*q+(x & 1)
            q, p = dest[edge], p+pay[edge]
            x >>= 1
        return p + fee[q]

    if cost(values[-1]) <= max(map(cost, values[:-1])):
        raise ValueError('spurious circuit result')
    return 'sat', x
