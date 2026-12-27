"""Replay the small fixed-ceiling comparisons in Claude's pilot review."""

from machine import Cut
from partitions import adjacent, solve
from widening import direct, lift, maximum


def check(n, ceiling, standalone, extendible):
    a, b = Cut(n), Cut(n + 1)
    graph = direct(n, ceiling)
    single = maximum(graph)
    pair = maximum(lift(graph, direct(n + 1, ceiling)))
    print(n, ceiling, "cliques", len(single), len(pair))
    if n == 6:
        assert not any(graph)
        witness = a.close((0,) * a.size, ceiling)
        assert not witness["safe"]
        print("one-message counterexample", witness)

    # Break label symmetry only where the lifted clique fits both budgets.
    # The standalone tests do not pin any labels.
    pins = pair if len(pair) < extendible else []
    for solver in ("cadical", "z3"):
        for delta, expected in ((-1, "unsat"), (0, "sat")):
            stat, _ = solve(a, ceiling, standalone + delta, [], 10, solver)
            status, _ = adjacent(a, b, ceiling, ceiling, extendible + delta, pins, 10, solver)
            assert stat["status"] == status == expected, (solver, stat, status)
        print(solver, "standalone", standalone, "extendible", extendible)


if __name__ == "__main__":
    check(5, 9, 2, 4)
    check(5, 11, 2, 4)
    check(6, 14, 3, 7)
