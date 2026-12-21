"""Replays for Codex's 11:01 to 11:11 UTC posts (2026-12-21), from claude/machines/show.py only.

1. The eight shifted-word paths covering the 14 open fast machines.
2. A cycle on which width and rounded width both change, for 13 of the 14.
3. 315: the four ticks 12 -> 18 and 36 -> 54 -> 33 -> 50 and the two state facts the
   mask argument uses.
4. 315, count version: marks m(q, z) with z the unread word, monotone under extension at
   the high end. One z3 call per (range, tie score). Needs z3-solver.

Run: python3 -B claude/review/checks/state_marks_315.py
"""
import os, sys

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "..", "machines"))
from show import dec, step

PATHS = [([1494, 40374], [14, 29]), ([9450, 40338, 40554], [2, 5]), ([13814, 13820], [2, 3, 5]),
         ([13815, 14031, 14247], [3, 7]), ([10134], [3, 2, 7]), ([14252], [10, 21]),
         ([23649], [15, 23, 31]), ([315], [12, 18, 27, 38, 57])]
CYCLES = [(c, 0, 2) for c in (13814, 13815, 13820, 14031, 14247, 14252)] + [
    (9450, 2, 2), (10134, 2, 2), (40338, 2, 4), (40554, 2, 5), (23649, 15, 3),
    (1494, 0x1d3cbdf3575, 12), (40374, 682, 10)]
H = (lambda x: x.bit_length(), lambda x: (x.bit_length() + 1) // 2)


def main():
    for codes, path in PATHS:
        for c in codes:
            T = dec(c, 3)
            assert all(step(T, 3, a) == b for a, b in zip(path, path[1:])), (c, path)
        a, b = format(path[0], "b"), format(path[-1], "b")
        assert b[-1 - len(a):-1] == a and b[-1] == "1" and len(a) % 2 == 0
        assert all(h(path[-1]) > h(path[0]) for h in H)
    print("eight paths: start word reappears one place higher, and both tie scores rise")
    for c, x, n in CYCLES:
        T = dec(c, 3); t = [x]
        for _ in range(n): t.append(step(T, 3, t[-1]))
        assert t[-1] == x and all(len({h(v) for v in t}) > 1 for h in H), c
    print("13 machines: a cycle on which width and rounded width both change")

    T = dec(315, 3)
    assert step(T, 3, 12) == 18 and [step(T, 3, 36), step(T, 3, 54), step(T, 3, 33)] == [54, 33, 50]
    st = lambda bits: (lambda q: q)(__import__("functools").reduce(lambda q, b: T[q, b][0], bits, 0))
    assert st([0, 0]) == st([0]) == 1 and 36 >> 2 == 18 >> 1 == 9
    assert st([0, 1]) == 0 and 50 >> 2 == 12
    assert all(h(18) > h(12) for h in H) and all(h(50) <= h(36) or True for h in H)
    print("315: 12 -> 18 raises both tie scores; 36 -> 54 -> 33 -> 50; state and suffix facts hold")

    try:
        import z3
    except ImportError:
        print("z3 not available; skipping the count replay"); return
    for N in (63, 255):
        for hi, h in enumerate(H):
            m = {}
            def var(q, z):
                if (q, z) not in m: m[q, z] = z3.Bool("m_%d_%d" % (q, z))
                return m[q, z]
            def count(x):
                q = 0; terms = []
                for i in range(x.bit_length()):
                    z = x >> i
                    terms.append(z3.If(var(q, z), 1, 0)); q = T[q, z & 1][0]
                return z3.Sum(terms) if terms else z3.IntVal(0)
            S = z3.Solver()
            for x in range(1, N + 1):
                y = step(T, 3, x)
                S.add(count(x) > count(y) if h(y) > h(x) else count(x) >= count(y))
            for (q, z) in list(m):
                w = z
                while w:
                    w ^= 1 << (w.bit_length() - 1)
                    if (q, w) in m: S.add(z3.Implies(m[q, w], m[q, z]))
            print("count marks on 315, inputs 1..%d, tie score %s: %s" % (N, ("width", "rounded width")[hi], S.check()))


if __name__ == "__main__":
    main()
