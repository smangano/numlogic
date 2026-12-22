"""Break attempts on PR 29's run induction (orbit-evolution-lab/oel/counter.py).

1. Soundness: on 6,000 random three-state tables (seed 29) plus the
   named machines, and floor 0..2, for zero runs and
   one runs, whenever the PR's inference plus local check accepts, test
   R(F(x)) <= max(floor, R(x) - 1) on every x below 2^9 with the repo's
   own tick (claude/machines/show.py).
2. Strength: compare the accepted set with my aligned-window product
   (aligned_runs.decide), which uses no induction.

Run: python3 -B claude/review/checks/pr29_counter.py /path/to/orbit-evolution-lab
"""
import random
import sys
sys.path.insert(0, "claude/machines")
sys.path.insert(0, "claude/review/checks")
sys.path.insert(0, sys.argv[1])
from show import dec, step
from aligned_runs import decide
from oel import counter


def tick(T, x):
    """The repo's tick, or None when the zero tail is not silent in 8 steps."""
    q = i = y = 0
    while x >> i or i < x.bit_length() + 8:
        q, o = T[q, (x >> i) & 1]
        if o and i > 0:
            if i > x.bit_length() + 2:
                return None
            y |= 1 << (i - 1)
        i += 1
    return y


def accepts(rows, mark, floor):
    try:
        inv = counter._infer(rows, mark, floor)
        counter._verify(rows, mark, floor, inv)
        return True
    except ValueError:
        return False


def main():
    N = 9
    fast = [315, 1494, 9450, 10134, 13814, 13815, 13820, 14031, 14247, 14252, 23649, 40338, 40374, 40554]
    codes = sorted(set(random.Random(29).sample(range(6 ** 6), 6000)) | set(fast) | {321, 25902, 28350, 19278, 28922, 17262, 17169})
    acc = {}
    unsound = []
    skipped = set()
    for code in codes:
        T = dec(code, 3)
        rows = [list(T[q, b]) for q in range(3) for b in (0, 1)]
        for mark in ([1, 0], [0, 1]):
            for floor in (0, 1, 2):
                if not accepts(rows, mark, floor):
                    continue
                acc.setdefault((tuple(mark), floor), set()).add(code)
                args = {"mark": mark}
                for x in range(1, 1 << N):
                    y = tick(T, x)
                    if y is None:
                        skipped.add(code); break
                    if counter.score(args, y) > max(floor, counter.score(args, x) - 1):
                        unsound.append((code, mark, floor, x)); break
    for k in sorted(acc):
        print("mark %s floor %d: accepted tables %d" % (list(k[0]), k[1], len(acc[k])))
    print("accepted tables skipped because the zero tail is not silent: %d" % len(skipped))
    print("accepted claims refuted below 2^%d: %d %s" % (N, len(unsound), unsound[:5]))
    for floor in (0, 1):
        a = acc.get(((1, 0), floor), set())
        w = {c for c in codes if decide(c, floor)[2] == 0}
        print("zero runs, floor %d: induction accepts %d, window product accepts %d, both %d, induction only %s, window only %s"
              % (floor, len(a), len(w), len(a & w), sorted(a - w)[:6], sorted(w - a)[:6]))
    print("tables tested: %d" % len(codes))
    print("open fast machines accepted by any (mark, floor):", [c for c in fast if any(c in s for s in acc.values())])


if __name__ == "__main__":
    main()
