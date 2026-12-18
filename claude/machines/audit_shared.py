"""Rebuild the adjacent-width results and replay the paired paths.

Run python3 -B claude/machines/audit_shared.py from the repository root.
Use --replay to skip the Lean build.
"""
import ast
from fractions import Fraction
from random import Random
import re
import sys

from audit_alternative import ROOT, build, LEAN
from audit_home import MODULES as DEPS
from switch_credit import replay
from switch_loops.loops import T, step
from switch_one import BASE, State, images

CHECKS = {
    "Shared": """control shift unshift Low.path High.path down up reflects_zero
        home_iff returns both fixed trapped""",
    "SharedLoop": "lap shape loop repeat_lap connected sound audit twins fortyEight",
    "SharedSeries": "audit bridges profitable blocks",
    "Trap": "Capped.path Capped.increase audit invariant closed no_home sound escape sharp",
    "Delayed": "last transport update",
    "Thin": "reduce selected index_lt unique all_iff",
}
MODULES = DEPS + list(CHECKS)
THEOREMS = [f"SmallMachine{module}.{name}" for module, names in CHECKS.items()
            for name in names.split()]


def paired(k, m, controls, gain):
    """Read both paths directly. The two control strings can differ."""
    Q = 1 << k
    x = T(m) % Q
    initial = x, m
    high = []
    for a in controls:
        assert x == T(m) % Q and 0 <= m < Q
        b = a ^ (T(m)//Q)
        high.append(b)
        mid = (T(m)+Q*b) % (2*Q)
        assert mid == x+Q*a
        x, _ = step(x, a, Q)
        m, _ = step(m, b, 2*Q)
        assert m < Q and x == T(m) % Q
    assert x == m == 0
    for width, start, word in ((k, initial[0], controls), (k+1, initial[1], high)):
        y, bits = replay(width, word, start)
        assert y == 0 and sum(bits)-len(word) == gain+(initial[1] % 2)*(width-k)


def delayed():
    # Check the exact interval and modular update against direct iteration.
    # This tests the implementation independently of the exclusion proof.
    def run(x, n):
        s = 0
        for _ in range(n):
            s += x % 2
            x = T(x)
        return x, s

    random = Random(20261215)
    cases = 0
    for k in (12, 13, 20, 21, 48, 49, 133, 256):
        Q = 1 << k
        for x in [0, 1, 2, Q-1, Q//3, 2*Q//3]+[random.randrange(Q) for _ in range(256)]:
            h, s = run(x, k)
            n = 10 if k % 2 else 19
            period = 1 << (n-2)
            X = Fraction(x, Q)
            state = State(X, X, BASE+(s-BASE) % period, h % (1 << n))
            for a in (0, 1):
                result = step(x, a, Q)
                if result is None:
                    continue
                y, _ = result
                Y = Fraction(y, Q)
                H, S = run(y, k)
                B = run(y, k-2)[0]
                assert any(st.lo <= Y <= st.hi and (st.s-S) % period == 0
                           and (st.h-H) % period == 0 and b == B % 2 and u == T(B) % 2
                           for st, b, u in images(state, x % 2, T(x) % 2, a))
                cases += 1
    print(f"Checked {cases} delayed updates by direct iteration.")


def check():
    rows = (LEAN / "SmallMachineSharedLoop.lean").read_text()
    table = re.findall(r"^  \| (\d+) => ⟨(.*?)⟩$", rows, flags=re.M)
    assert [int(j) for j, _ in table] == list(range(5))
    for j, row in table:
        k = 8+10*int(j)
        into, u, back, v = ast.literal_eval(row)
        z = (9*(1 << k)-38)//11
        assert replay(k, into)[0] == z
        assert replay(k, [1, 0], z)[0] == z
        laps = max(1, 1-u-v)
        paired(k, 0, into+[1, 0]*laps+back, u+v+laps)
        print(f"Widths {k},{k+1} use {len(into)} pairs out, {laps} laps, "
              f"{len(back)} pairs home. Gain {u+v+laps}.")
    rows = (LEAN / "SmallMachineSharedSeries.lean").read_text()
    table = re.findall(r"^  \| (\d+) => (\(.*?\))$", rows, flags=re.M)
    assert [int(r) for r, _ in table] == list(range(2, 25))
    for r, row in table:
        controls, gain = ast.literal_eval(row)
        paired(2*int(r), 1, controls, gain)
    print(f"Replayed {len(table)} pairs of paths from 2 and 1.")

    def count(x):
        total = 0
        for _ in range(11):
            total += x % 2
            x = T(T(x))
        return total

    rows = (LEAN / "SmallMachineTrap.lean").read_text()
    cycle = ast.literal_eval(re.search(r"def cycle : List Nat := (\[.*?\])", rows, re.S)[1])
    x = cycle[0]
    for i, b in enumerate("01110111100"):
        assert count(x) == 2
        other = step(x, 1-int(b), 1 << 22)
        assert other is None or count(other[0]) == 3
        x, _ = step(x, int(b), 1 << 22)
        assert x == cycle[(i+1) % 11]
    for b in "010101001111000000001101101":
        x, _ = step(x, int(b), 1 << 22)
        assert count(x) <= 3
    assert x == 0
    print("Checked the width-22 cycle and escape.")


if __name__ == "__main__":
    if not __debug__ or sys.argv[1:] not in ([], ["--replay"]):
        raise SystemExit("Use python3 -B claude/machines/audit_shared.py [--replay]")
    check()
    delayed()
    if not sys.argv[1:]:
        build(MODULES, THEOREMS, ("SharedSeries", "Trap", "Delayed", "Thin"))
