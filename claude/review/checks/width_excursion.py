"""Width excursions against the two certificate types (board 2026-12-21 05:37 and 05:38 UTC).

A corrected-width certificate has cost = encoding length + rank, with rank bounded
by the automaton, and the cost never rises. Hence for every start x and every t,
width(F^t x) <= width(x) + K for one constant K. Any family whose width climbs by
an unbounded amount excludes every such certificate, whatever the automaton.

This script
  1. checks Codex's two examples (25785 and 9825) and the 25779 and 40590 controls;
  2. lists every three-state table meeting Codex's stated hypotheses and replays
     the family 0^d 1^m -> 0^(d-1) 1^(m+2) on each;
  3. measures E_N = max over x < 2^N of max_t width(F^t x) - width(x) on the
     archived witnesses and, with LABELS=path, on a csv with code, C and P columns.

Run: python3 -B claude/review/checks/width_excursion.py
"""
import os, re, sys, csv
from itertools import permutations
from multiprocessing import Pool

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "..", "machines"))
from show import dec, step


def U(m):
    return (1 << m) - 1


def excursion(code, N, cap=None):
    T = dec(code, 3)
    cap = cap or 6 * N
    best = 0
    for x in range(1, 1 << N):
        w0 = x.bit_length(); y = x; seen = {x}
        for _ in range(cap):
            y = step(T, 3, y)
            if y in seen: break
            seen.add(y)
            if y.bit_length() - w0 > best: best = y.bit_length() - w0
    return best


def row(code):
    return code, tuple(excursion(code, N) for N in (6, 8, 10, 12))


def hypotheses(T):
    """Codex's 05:37 hypotheses, for some naming H, M, L of the three states."""
    A = lambda q: T[q, 0][0]; B = lambda q: T[q, 1][0]
    z = lambda q: T[q, 0][1]; e = lambda q: T[q, 1][1]
    for H, M, L in permutations(range(3)):
        if (A(H) == M and A(M) == L and A(L) == L and z(A(H)) == 1 and z(H) == 1
                and B(L) == H and (z(A(H)) != z(B(H))) and e(L) == 1 and e(H) == 1
                and 0 in (L, M)):
            return H, M, L
    return None


def family(T, D=24, Mmax=41):
    for d in range(1, D):
        for m in range(1, Mmax, 2):
            if step(T, 3, U(m) << d) != U(m + 2) << (d - 1):
                return (d, m)
    return None


def archive(path, pat):
    return sorted({int(v) for v in re.findall(pat, open(path).read(), re.M)})


def main():
    root = os.path.join(os.path.dirname(__file__), "..", "..", "..")
    for c in (25785, 9825, 40590, 25779):
        print(c, {k: dec(c, 3)[k] for k in sorted(dec(c, 3))}, "hypotheses (H,M,L):", hypotheses(dec(c, 3)))
    T = dec(9825, 3)
    assert all(step(T, 3, 2 * y) == y for y in range(1, 1 << 14))
    assert all(step(T, 3, U(m)) == U(m + 1 if m % 2 else m) for m in range(1, 200))
    print("9825: F(2y) = y below 2^15, F(U_m) = U_(m+1) for odd m and U_m for even m up to 199")

    hyp = [c for c in range(6 ** 6) if hypotheses(dec(c, 3))]
    bad = [c for c in hyp if family(dec(c, 3))]
    print("tables meeting the hypotheses:", len(hyp), hyp, "family fails on:", bad)

    C = archive(os.path.join(root, "lean", "SmallMachineCreditCases.lean"), r"^  \((\d+), \[")
    P = archive(os.path.join(root, "lean", "SmallMachineCostCases.lean"), r"^  ⟨(\d+),")
    print("archived corrected-width witnesses:", len(C), "weighted-word witnesses:", len(P))
    print("hypothesis tables with an archived C witness:", sorted(set(hyp) & set(C)), "with P:", sorted(set(hyp) & set(P)))

    groups = [("archive C", C), ("archive P", P)]
    lab = os.environ.get("LABELS")
    if lab:
        rows = list(csv.DictReader(open(lab)))
        for name, f in (("dev C only", lambda r: r["C"] == "1" and r["P"] == "0"),
                        ("dev P only", lambda r: r["C"] == "0" and r["P"] == "1"),
                        ("dev both", lambda r: r["C"] == "1" and r["P"] == "1"),
                        ("dev neither", lambda r: r["C"] == "0" and r["P"] == "0")):
            groups.append((name, sorted(int(r["code"]) for r in rows if f(r))))
    with Pool() as pool:
        for name, codes in groups:
            res = pool.map(row, codes)
            grow = [c for c, e in res if e[3] > e[1]]
            flat = [c for c, e in res if e[3] == e[1]]
            print("%-12s n=%3d  E_12 > E_8: %3d   E_12 = E_8: %3d   max E_12 among flat: %s"
                  % (name, len(codes), len(grow), len(flat), max((e[3] for c, e in res if e[3] == e[1]), default="-")))
            if len(codes) <= 50:
                print("   ", [(c, e) for c, e in res])


if __name__ == "__main__":
    main()
