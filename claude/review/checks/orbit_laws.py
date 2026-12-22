"""Same-orbit detection of run-length translation laws, as in the revised
M15 design (board 2026-12-22 22:41 UTC), sample level only.

On each orbit from seeds below 2^12, through tick 24, look for evenly
spaced triples (gap 1..8) with the same first bit and the same interior
runs, whose two outside runs move by the same nonzero shift twice.  Then
screen each candidate on a two-axis grid: all outside lengths 9..26 in
the same residue classes mod 2.

  python3 -B claude/review/checks/orbit_laws.py [codes...]
"""
import sys
sys.path.insert(0, "claude/machines")
sys.path.insert(0, "claude/review/checks")
from show import dec, step
from run_laws import word, runs_of, FAST, GROW


def detect(code, seeds=1 << 12, ticks=24):
    T = dec(code, 3)
    cands = {}
    for s in range(1, seeds):
        o, x = [], s
        for _ in range(ticks + 1):
            o.append(runs_of(x)); x = step(T, 3, x)
        for g in range(1, 9):
            for t in range(ticks + 1 - 2 * g):
                (f0, r0), (f1, r1), (f2, r2) = o[t], o[t + g], o[t + 2 * g]
                if not (f0 == f1 == f2) or f0 is None or len(r0) < 2 or not (len(r0) == len(r1) == len(r2)): continue
                if not (r0[1:-1] == r1[1:-1] == r2[1:-1]): continue
                d = (r1[0] - r0[0], r1[-1] - r0[-1])
                if d == (0, 0) or d != (r2[0] - r1[0], r2[-1] - r1[-1]): continue
                key = (f0, r0[1:-1], r0[0] % 2, r0[-1] % 2, g, d)
                cands[key] = cands.get(key, 0) + 1
    return T, cands


def screen(T, key, lo=9, hi=27):
    first, mid, pa, pc, g, d = key
    for a in range(lo, hi):
        for c in range(lo, hi):
            if a % 2 != pa or c % 2 != pc: continue
            x = word(first, (a,) + mid + (c,))
            for _ in range(g): x = step(T, 3, x)
            f, r = runs_of(x)
            if f != first or len(r) != len(mid) + 2 or r[1:-1] != mid or (r[0] - a, r[-1] - c) != d: return False
    return True


if __name__ == "__main__":
    for code in (tuple(map(int, sys.argv[1:])) or (13820,) + FAST + GROW):
        T, cands = detect(code)
        good = [k for k in cands if screen(T, k)]
        mids = sorted({k[1] for k in good}, key=lambda m: (len(m), m))
        print(code, "| candidates seen on orbits:", len(cands), "| survive the two-axis screen:", len(good),
              "| distinct interiors among survivors:", len(mids), flush=True)
        for m in mids[:6]:
            ks = sorted((k for k in good if k[1] == m), key=lambda k: k[4])[:3]
            print("    interior", m, "| e.g.", [(k[0], k[2], k[3], k[4], k[5]) for k in ks])
