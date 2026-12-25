"""Independent check of a log written by cegar.py.

    python3 -B claude/review/checks/structure-1494/cegar_check.py claude/review/checks/structure-1494/cegar-1494.log

1. Every refuted word is solved again, by a different solver (Glucose 4 instead of CaDiCaL), and must be
   unsatisfiable in the free model with the same number of kept bits.
2. The automaton of gap sequences that avoid the forbidden patterns is rebuilt naively (a state is the longest
   suffix of what was read that is a prefix of a forbidden pattern; no failure links).
3. The largest mean gain rho of a cycle of that automaton is computed, and proved by a potential: numbers phi(s)
   with phi(t) >= phi(s) + gain - rho * ticks on every edge s -> t.  Summed along any path this gives
   gain <= rho * ticks + (largest phi - smallest phi).  The inequality is asserted edge by edge with exact fractions.
4. A cycle with exactly that mean gain is exhibited, so rho is the best this list can give.
The script prints the widest row that the list needs: the largest (kept bits + length) over the refuted words.
"""
import sys
from fractions import Fraction

from pysat.solvers import Glucose4

from satclimb import build_word

KEEP = 8


def kept(word):
    lo = cur = 0
    for m in word:
        cur += 2 if m == "G" else -1
        lo = min(lo, cur)
    return KEEP - lo


def patterns_of(bad_word):
    assert bad_word[0] == "S"
    body, last = bad_word[:-1], bad_word[-1]
    gaps = [len(p) for p in body.split("S")[1:]]
    assert max(gaps) <= 3
    if last == "S":
        return [tuple(gaps)]
    return [tuple(gaps[:-1] + [g]) for g in range(gaps[-1] + 1, 4)]


def main(path):
    words = []
    for line in open(path):
        parts = line.split()
        if parts and parts[0] == "forbid":
            words.append(parts[1])
    need = 0
    for i, w in enumerate(words):
        k = kept(w)
        need = max(need, k + len(w))
        B, _ = build_word(w, k, True)
        with Glucose4(bootstrap_with=B.clauses) as s:
            assert not s.solve(), f"word {i} is satisfiable: {w}"
    print(f"{len(words)} refuted words: all unsatisfiable again (Glucose 4); longest {max(map(len, words))} ticks; "
          f"they apply to every row of at least {need} bits", flush=True)

    forbidden = sorted({p for w in words for p in patterns_of(w)})
    prefixes = {p[:i] for p in forbidden for i in range(len(p))}

    def is_bad(seq):
        return any(seq[i:] in fset for i in range(len(seq)))

    fset = set(forbidden)

    def step(state, g):
        seq = state + (g,)
        if is_bad(seq):
            return None
        for i in range(len(seq) + 1):
            if seq[i:] in prefixes:
                return seq[i:]

    states, stack, edges = {()}, [()], []
    while stack:
        s = stack.pop()
        for g in range(4):
            t = step(s, g)
            if t is None:
                continue
            edges.append((s, g, t))
            if t not in states:
                states.add(t)
                stack.append(t)
    print(f"{len(forbidden)} forbidden gap patterns, {len(states)} states, {len(edges)} edges", flush=True)

    def potential(rho):
        """Longest-path potentials for the weights gain - rho * ticks, or None if some cycle is positive."""
        phi = dict.fromkeys(states, Fraction(0))
        for _ in range(len(states) + 1):
            changed = False
            for s, g, t in edges:
                v = phi[s] + (g - 2) - rho * (g + 1)
                if v > phi[t]:
                    phi[t], changed = v, True
            if not changed:
                return phi
        return None

    def better_cycle(rho):
        """Some cycle with mean gain above rho, found by following predecessor links, or None."""
        phi, back, hit = dict.fromkeys(states, Fraction(0)), {}, None
        for _ in range(len(states) + 1):
            hit = None
            for s, g, t in edges:
                v = phi[s] + (g - 2) - rho * (g + 1)
                if v > phi[t]:
                    phi[t], back[t], hit = v, (s, g), t
            if hit is None:
                return None
        for _ in states:
            hit = back[hit][0]
        gaps, v = [], hit
        while True:
            s, g = back[v]
            gaps.append(g)
            v = s
            if v == hit:
                return gaps[::-1]

    rho, cycle = Fraction(-2), None
    while True:
        c = better_cycle(rho)
        if c is None:
            break
        rho, cycle = Fraction(sum(g - 2 for g in c), sum(g + 1 for g in c)), c
    phi = potential(rho)
    assert phi is not None
    assert all(phi[t] >= phi[s] + (g - 2) - rho * (g + 1) for s, g, t in edges)
    spread = max(phi.values()) - min(phi.values())
    print(f"ceiling {rho} = {float(rho):.5f} bits per tick: certified by a potential on every edge "
          f"(the potential varies by {float(spread):.1f} bits)")
    # the cycle is a closed walk of the automaton with exactly that mean
    s0 = None
    for start in states:
        s, ok = start, True
        for g in cycle * 3:
            s = step(s, g)
            if s is None:
                ok = False
                break
        if ok:
            s0 = start
            break
    assert s0 is not None and Fraction(sum(g - 2 for g in cycle), sum(g + 1 for g in cycle)) == rho
    print(f"attained by the gap cycle {''.join(map(str, cycle))} ({sum(g + 1 for g in cycle)} ticks, gain {sum(g - 2 for g in cycle)}), "
          f"which this list does not exclude")


if __name__ == "__main__":
    main(sys.argv[1])
