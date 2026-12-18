"""Brute-force check of avoid.cpp on all seeds below 2^L, and the exact
2-adic law of the death time (a Markov chain on residues mod 2^MB)."""
import sys, subprocess
from fractions import Fraction


def death(n, mb, fmask, cap=100000):
    t = 0
    while True:
        if n in (1, 2, 4):
            return None
        if (fmask >> (n % (1 << mb))) & 1:
            return t
        n = 3 * n + 1 if n & 1 else n // 2
        t += 1


def law(mb, fmask, tmax):
    """P(death time = t) for a Haar-random 2-adic integer."""
    M = 1 << mb
    p = {r: Fraction(1, M) for r in range(M)}
    out = []
    for t in range(tmax + 1):
        out.append(sum(v for r, v in p.items() if (fmask >> r) & 1))
        q = {}
        for r, v in p.items():
            if (fmask >> r) & 1 or v == 0:
                continue
            if r & 1:
                q[(3 * r + 1) % M] = q.get((3 * r + 1) % M, 0) + v
            else:
                for x in (r // 2, r // 2 + M // 2):
                    q[x] = q.get(x, 0) + v / 2
        p = q
    return out


if __name__ == "__main__":
    exe, mb, fmask, L = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    out = subprocess.run([exe, str(mb), str(fmask), str(L), "8", "5"], capture_output=True, text=True).stdout
    head = [l for l in out.splitlines() if l.startswith("# nodes")][0]
    maxleaf = int(head.split("maxLeafSteps=")[1])
    conv = int(head.split("converged=")[1].split()[0])
    H = {int(l.split()[1]): (int(l.split()[2]), int(l.split()[3])) for l in out.splitlines() if l.startswith("H ")}
    brute, bmin, bconv = {}, {}, 0
    for n in range(1, 1 << L):
        d = death(n, mb, fmask)
        if d is None:
            bconv += 1
        else:
            brute[d] = brute.get(d, 0) + 1
            bmin.setdefault(d, n)
    bad = [t for t in set(brute) | set(H) if t >= maxleaf and (brute.get(t, 0), bmin.get(t)) != H.get(t, (0, None))]
    print(f"L={L} maxLeafSteps={maxleaf} converged {conv} vs {bconv}; mismatches at t>=maxLeaf: {bad}")
    lw = law(mb, fmask, 60)
    print("t  brute  2^L*law")
    for t in (0, 1, 2, 3, 5, 8, 12, 16, 20, 30, 40):
        print(t, brute.get(t, 0), float(lw[t] * (1 << L)))
