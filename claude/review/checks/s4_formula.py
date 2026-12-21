"""What S_4(F) is, in terms of the transition and emission tables (board 2026-12-21 03:06 UTC).

Claim:  S_n(F) = sum over states q of  pi_n(q) * g(q),  where
  pi_n(q) = fraction of n-bit inputs (low bit first, from state 0) that leave the scanner in q,
  g(q)    = 1 if the two successors of q emit different bits on a zero,
            i.e. out(next(q,0), 0) != out(next(q,1), 0).
The discarded first emission only shifts indices, and the padding supplies the zero that is read
one step after the new bit.  S_n never looks at out(., 1).

Run:  python3 -B claude/review/checks/s4_formula.py
"""
import os
import sys
from collections import Counter, defaultdict
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "machines"))
from show import dec, step


def S_direct(T, n):
    return Fraction(sum(((step(T, 3, x) >> n) & 1) != ((step(T, 3, x + (1 << n)) >> n) & 1) for x in range(1 << n)), 1 << n)


def pi(T, n):
    p = {0: Fraction(1)}
    for _ in range(n):
        new = defaultdict(Fraction)
        for q, w in p.items():
            for b in (0, 1):
                new[T[q, b][0]] += w / 2
        p = new
    return p


def g(T, q):
    return int(T[T[q, 0][0], 0][1] != T[T[q, 1][0], 0][1])


def S_formula(T, n):
    return sum(w * g(T, q) for q, w in pi(T, n).items())


def codes():
    out = []
    for line in open(os.path.join(HERE, "..", "..", "machines", "p3b.txt")):
        f = line.split()
        if f and f[0].isdigit():
            out.append(int(f[0]))
    return sorted(set(out))


def main():
    cs = codes()
    Ts = {c: dec(c, 3) for c in cs}
    ok = all(S_direct(T, n) == S_formula(T, n) for T in Ts.values() for n in (1, 2, 3, 4, 5, 6))
    print("%d tables: formula equals the direct count for n = 1..6: %s" % (len(cs), ok))
    print("S_4 takes %d values: %s" % (len({S_formula(T, 4) for T in Ts.values()}),
                                       dict(sorted(Counter(str(S_formula(T, 4)) for T in Ts.values()).items(), key=lambda kv: Fraction(kv[0])))))
    # the pair that motivated M10
    for c in (315, 321):
        T = dec(c, 3)
        print("  %d: g = %s, pi_4 = %s, S_4 = %s" % (c, [g(T, q) for q in range(3)], [str(pi(T, 4).get(q, 0)) for q in range(3)], S_formula(T, 4)))
    # how much does S_4 know beyond g?
    by_g = defaultdict(set)
    for T in Ts.values():
        by_g[tuple(g(T, q) for q in range(3))].add(S_formula(T, 4))
    print("values of S_4 for each g:", {k: sorted(map(str, v), key=Fraction) for k, v in sorted(by_g.items())})
    # does width four suffice?  compare with n = 3, 5, 8, 12 and the limit behaviour
    for m in (3, 5, 8, 12):
        same = sum(S_formula(T, 4) == S_formula(T, m) for T in Ts.values())
        side = sum((S_formula(T, 4) > Fraction(1, 2)) == (S_formula(T, m) > Fraction(1, 2)) and
                   (S_formula(T, 4) == 0) == (S_formula(T, m) == 0) for T in Ts.values())
        print("  S_4 == S_%d on %d tables; same side of 0 and 1/2 on %d" % (m, same, side))
    osc = sum(abs(S_formula(T, 12) - S_formula(T, 13)) > Fraction(1, 100) for T in Ts.values())
    print("tables where S_n still moves by more than 0.01 between n = 12 and 13 (periodic state chain): %d" % osc)
    # archived proof kinds
    sys.path.insert(0, os.path.join(HERE, "..", "..", "machines"))
    try:
        from cost import RULES
        from width_credit import DEPTH
        P = sorted({r[0] for r in RULES})
        C = sorted(DEPTH)
        for name, s in (("C (width with a final correction)", C), ("P (weighted words)", P)):
            print("%s, %d tables: S_4 values %s" % (name, len(s), dict(sorted(Counter(str(S_formula(dec(c, 3), 4)) for c in s).items(), key=lambda kv: Fraction(kv[0])))))
            print("     g patterns %s" % dict(Counter(tuple(g(dec(c, 3), q) for q in range(3)) for c in s)))
    except Exception as e:                                    # archive modules are optional
        print("archive modules not importable:", e)


if __name__ == "__main__":
    main()
