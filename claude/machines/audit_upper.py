"""Rebuild the odd-count bounds and independently replay the two arms.

Run from the repository root with python3 -B claude/machines/audit_upper.py.
"""
from audit_alternative import build
from audit_home import MODULES as DEPS
from audit_single import Graph
from switch_single import T, parity

CHECKS = {
    "Top": "odd arms different drop attained ceiling second compensate",
    "PowerOrder": "lock",
    "ForkOrder": "recover separate readA readB lock",
    "Branch": """mem_children bounds potential budget exact_outputs list_budget
        iterate lower count cover""",
    "Clean": "lowerHalf oddStep evenMiddle evenStep",
    "OddBudget": """exactCharge ordinary shorter account universal budget sizeWord upper cycle
        increase credit halfStep halfPath half fromAllWords path reachable""",
}
MODULES = DEPS + ["Thin", "Single", "SingleTime", "Delayed", "ReturnDigits",
                  "ReturnFork", "ReturnSieve", "ReturnWord"] + list(CHECKS)
THEOREMS = [f"SmallMachine{module}.{name}" for module, names in CHECKS.items()
            for name in names.split()]


def trace(g, x, alt):
    """Replay actual pairs and record the state after every prefix."""
    path, ticks = [x], []
    for i in range(g.length-alt):
        u = path[-1]
        a = max(g.guard(u), parity(u, g.k)[1] % 2) ^ (alt if i == 0 else 0)
        m = (T(u)+a*(g.Q//2)) % g.Q
        y = T(m) % g.Q
        assert y == g.pair(u, a)
        ticks.extend((u % 2, m % 2))
        path.append(y)
    assert path[-1] == g.move(x, alt)
    return path, ticks


def check_fork(g, x):
    assert g.survives(x)
    k, Q, r = g.k, g.Q, g.k//2
    parent = parity(x, k)[0]
    s = sum(parent[1:])
    arms = [trace(g, x, alt) for alt in (0, 1)]
    children = [path[-1] for path, _ in arms]
    fork = all(g.survives(y) for y in children)
    for (path, ticks), y in zip(arms, children):
        child = parity(y, k)[0]
        assert (ticks+child)[:k] == parent
        if fork:
            cost, elapsed = sum(ticks), len(ticks)
            assert 2*cost+2*(y % 2)+2*r <= elapsed+2*(x % 2)+2*s

    for d in range(1, g.length):
        mod = 4**d
        ends, reads = [], []
        for alt, (path, ticks) in enumerate(arms):
            suffix, end = parity(path[d], k-2*d)
            assert suffix == parent[2*d:]
            word = parity(end, 2*d)[0]
            # The child read starts at offset 0 or 2 at even width,
            # and at -1 or 1 at odd width. Offset -1 uses the last actual tick.
            y = children[alt]
            assert word == (ticks+parity(y, k)[0])[k:k+2*d]
            assert word[::2] == ([alt, 1-alt]+[0]*d)[:d]
            ones = [i for i, bit in enumerate(word) if bit]
            reads.append(-sum((1 << i)*pow(3, -j-1, mod) for j, i in enumerate(ones)))
            assert (end-reads[-1]) % mod == 0
            ends.append(end)
        delta, rem = divmod(mod*(arms[0][0][d]-arms[1][0][d]), Q)
        assert rem == 0 and delta % 2 == 1
        t = sum(parent[2*d:])
        assert ends[0]-ends[1] == 3**t*delta
        assert (reads[0]-reads[1]-pow(3, t, mod)*delta) % mod == 0
    return fork, tuple(sum(parity(z, k)[0][1:]) for z in [x]+children)


def replay():
    survivors = forks = 0
    for k in range(5, 18):
        g = Graph(k)
        for x in range(g.Q):
            if g.encounter(x) and g.survives(x):
                survivors += 1
                forks += check_fork(g, x)[0]
    assert (survivors, forks) == (88, 2)
    g = Graph(52)
    x = (8*g.Q-2)//9
    assert check_fork(g, x) == (True, (27, 14, 14))
    assert [g.move(x, a) for a in [0, 1]] == [688701161767822, 573715819923014]
    assert [parity(g.move(x, a), 4)[0][3] for a in [0, 1]] == [1, 0]
    assert check_fork(Graph(54), 17314854067393198) == (True, (20, 21, 21))
    for k, x in [(44, 1053176558862), (70, 314649945869779520782),
                 (90, 309715541224408312661403822)]:
        assert check_fork(Graph(k), x)[0]
    print(f"Checked {survivors} survivors through width 17 and forks at 44, 52, 54, 70 and 90.")


def growth():
    # With b=floor(d/1024), the exponential factor raised to power 1024
    # is at most (19/5)^1024 (1025/1024)^3072 (21*1024^3).
    assert 19**1024*1025**3072*21*1024**3*100**1024 < 5**1024*1024**3072*391**1024
    assert 391**100 < 100**100*4**99


if __name__ == "__main__":
    growth()
    replay()
    build(MODULES, THEOREMS, tuple(CHECKS))
