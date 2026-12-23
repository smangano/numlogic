"""Screen of a richer rule format (board 2026-12-22, after the M15 review).

A rule: a word is a list of alternating runs, low bit first.  Some runs
are variable, the rest are fixed.  After g ticks the word has the same
number of runs, the fixed runs are unchanged, and each variable run has
moved by its own constant shift.  Any number of runs may vary.

Detection: on each orbit from seeds below 2^SEEDS, through TICKS ticks,
evenly spaced triples (gap 1..8) with the same first bit and run count
whose run lengths move by the same nonzero vector twice.

Screen: every variable run is set independently to its observed length
plus 6, 12 or 18 (same class mod 6), fixed runs kept, and the rule must
hold after g ticks on the whole grid.  Sample level only, not a proof.

  python3 -B claude/review/checks/multi_laws.py [codes...]
"""
import sys
from itertools import product
sys.path.insert(0, "claude/machines")
sys.path.insert(0, "claude/review/checks")
from show import dec, step
from run_laws import word, runs_of, FAST, GROW

SEEDS, TICKS, MAXVAR = 14, 32, 5
STEPS = (6, 12, 18)


def detect(T):
    cands = {}
    for s in range(1, 1 << SEEDS):
        o, x = [], s
        for _ in range(TICKS + 1):
            o.append(runs_of(x)); x = step(T, 3, x)
        for g in range(1, 9):
            for t in range(TICKS + 1 - 2 * g):
                (f0, r0), (f1, r1), (f2, r2) = o[t], o[t + g], o[t + 2 * g]
                if f0 is None or not (f0 == f1 == f2) or not (len(r0) == len(r1) == len(r2)): continue
                d = tuple(b - a for a, b in zip(r0, r1))
                if not any(d) or d != tuple(b - a for a, b in zip(r1, r2)): continue
                if sum(1 for v in d if v) > MAXVAR: continue
                # key: fixed runs exact, variable runs by class mod 6
                key = (f0, tuple(("v", a % STEPS[0]) if v else a for a, v in zip(r0, d)), g, d)
                if key not in cands: cands[key] = r0
    return cands


def screen(T, key, r0):
    first, _, g, d = key
    var = [i for i, v in enumerate(d) if v]
    for ks in product(STEPS, repeat=len(var)):
        r = list(r0)
        for i, k in zip(var, ks): r[i] += k
        x = word(first, r)
        for _ in range(g): x = step(T, 3, x)
        f, out = runs_of(x)
        if f != first or len(out) != len(r) or any(b - a != v for a, b, v in zip(r, out, d)): return False
    return True


def kind(key):
    """drain: only the low run of zeros shrinks, with or without the top run
    changing.  Otherwise the rule is counted by its number of variable runs."""
    first, _, g, d = key
    nz = [i for i, v in enumerate(d) if v]
    if first == 0 and set(nz) <= {0, len(d) - 1}: return "drain"
    return "%d variable" % len(nz) if len(nz) < 3 else "3 or more variable"


if __name__ == "__main__":
    args = [a for a in sys.argv[1:] if not a.startswith("-")]
    for a in sys.argv[1:]:
        if a.startswith("--seeds="): SEEDS = int(a[8:])
        if a.startswith("--ticks="): TICKS = int(a[8:])
        if a.startswith("--step="): STEPS = tuple(int(a[7:]) * i for i in (1, 2, 3))
    for code in (tuple(map(int, args)) or (13820,) + FAST + GROW):
        T = dec(code, 3)
        cands = detect(T)
        good = [k for k, r0 in cands.items() if screen(T, k, r0)]
        tally = {}
        for k in good: tally[kind(k)] = tally.get(kind(k), 0) + 1
        real = [k for k in good if kind(k) != "drain"]
        print(code, "| candidates:", len(cands), "| survive:", len(good), "|", dict(sorted(tally.items())),
              "| net width changes of non-drains:", sorted({sum(k[3]) for k in real})[:8], flush=True)
        seen = set()
        for k in sorted(real, key=lambda k: (-sum(1 for v in k[3] if v), len(k[1]), k[2])):
            sig = (k[0], len(k[1]), k[2], k[3])
            if sig in seen: continue
            seen.add(sig)
            if len(seen) > 6: break
            print("    first bit", k[0], "| runs", [("*%d" % a[1]) if isinstance(a, tuple) else a for a in k[1]],
                  "|", k[2], "ticks | shift", k[3])
