"""Make the class A / class B verdicts of classify.py into checkable proofs.

For the original map C and a set F of residues mod 2^m, print
  * every strongly connected component of the F-avoiding residue graph,
  * for a single-cycle component: the rational fixed point of its parity word
    (an orbit that stays there forever equals it, so it must be a positive
    integer cycle; only 1 -> 4 -> 2 is),
  * for a component with several cycles: its maximum cycle mean mu in log2
    units per step (Karp).  mu < 0 means log2(n) + table decreases there for
    every n > 1 / (3 ln 2 |mu|).
Usage: certify.py m r1 [r2 ...]
"""
import sys, math
from fractions import Fraction
import classify

LOG3 = math.log2(3)


def cycle_fixed_point(cyc_start, comp, succ):
    """Fixed point of the affine map along the simple cycle through cyc_start."""
    cs, v, a, b = set(comp), cyc_start, Fraction(1), Fraction(0)
    while True:
        if v & 1:
            a, b = 3 * a, 3 * b + 1
        else:
            a, b = a / 2, b / 2
        v = next(x for x in succ[v] if x in cs)
        if v == cyc_start:
            return b / (1 - a)


def max_cycle_mean(comp, succ):
    comp = list(comp); cs = set(comp); n = len(comp)
    NEG = float("-inf")
    D = [{v: (0.0 if v == comp[0] else NEG) for v in comp}]
    for k in range(1, n + 1):
        cur = {v: NEG for v in comp}
        for u in comp:
            if D[-1][u] == NEG:
                continue
            w = LOG3 if u & 1 else -1.0
            for x in succ[u]:
                if x in cs and D[-1][u] + w > cur[x]:
                    cur[x] = D[-1][u] + w
        D.append(cur)
    best = NEG
    for v in comp:
        if D[n][v] == NEG:
            continue
        best = max(best, min((D[n][v] - D[k][v]) / (n - k) for k in range(n) if D[k][v] != NEG))
    return best


def main():
    m = int(sys.argv[1]); F = [int(x) for x in sys.argv[2:]]
    succ = classify.build_C(m)
    nodes = set(range(1 << m)) - set(F)
    verdict = "proved"
    for comp in classify.sccs(nodes, succ):
        cs = set(comp)
        inner = sum(1 for v in comp for x in succ[v] if x in cs)
        if inner == 0:
            continue
        if inner == len(comp):
            x = cycle_fixed_point(comp[0], comp, succ)
            print(f"  single cycle {sorted(comp)}: an orbit staying here is the rational point {x}")
        else:
            mu = max_cycle_mean(comp, succ)
            if mu < 0:
                print(f"  component {sorted(comp)}: max cycle mean {mu:.4f} < 0, descent for n > {1 / (3 * math.log(2) * -mu):.1f}")
            else:
                print(f"  component {sorted(comp)}: max cycle mean {mu:.4f} > 0, NOT covered")
                verdict = "not covered"
    print(f"avoid {F} mod {1 << m}: {verdict}")


if __name__ == "__main__":
    main()
