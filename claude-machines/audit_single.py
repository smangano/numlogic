"""Audit the encounter reduction, the time gap, and the optimal routes.

python3 -B claude-machines/audit_single.py
python3 -B claude-machines/audit_single.py --replay [encounters-5-54.txt]

Pass a saved run of switch_encounters 5 54 for a separate check against
full residue enumeration at small widths and replay of every printed witness.
"""
from collections import Counter
from pathlib import Path
import re
import sys

from audit_alternative import build
from audit_home import MODULES as DEPS
from switch_single import T

CHECKS = {
    "Single": """Capped.reach Capped.append Capped.raise Blocked.pos Blocked.edge
        lawful balance decrease Stuck.next Stuck.run rigid Spot.free Spot.guard
        Spot.bits delay_formula free_wire Spot.test transport inserted encounter
        Spot.ordinary Spot.exchange Spot.short closed reduction necessary criterion splice""",
    "SingleOdd": "keep invariant obstruction exact_test",
    "SingleTime": "valid fixed first_zero unique suffix wait prompt gap",
    "SingleStart": "profile total start",
    "SingleFamily": "Route.sound zero tail length common upper optimal families",
    "SingleLift": "equation lift pattern fast exact_time",
    "SingleSix": "audit invariant confined trapped escape sharp home depth_three",
}
MODULES = DEPS + ["Thin"] + list(CHECKS)
THEOREMS = [f"SmallMachine{module}.{name}" for module, names in CHECKS.items()
            for name in names.split()]


class Graph:
    def __init__(self, k):
        self.k, self.Q = k, 1 << k
        self.cap = 2-k % 2
        self.length = (k+1)//2

    def guard(self, x):
        return int(x % 2 == 1 and 3*x+1 >= 2*self.Q)

    def read(self, x):
        count = self.k % 2*self.guard(x)
        for i in range(self.k):
            if i % 2 == self.k % 2:
                count += x % 2
            x = T(x)
        return count, x % 2

    def pair(self, x, a):
        assert self.guard(x) <= a <= 1 and 0 <= x < self.Q
        return T((T(x)+a*(self.Q//2)) % self.Q) % self.Q

    def encounter(self, x):
        return self.read(x)[0] == 1 and (T(x) if self.k % 2 else T(T(x))) % 2 == 1

    def survives(self, x):
        assert self.encounter(x) and not self.guard(x)
        y = self.pair(x, self.read(x)[1])
        return self.guard(y) == 1 and not self.read(y)[1]

    def move(self, x, alt):
        for i in range(self.length-alt):
            a = max(self.guard(x), self.read(x)[1])
            x = self.pair(x, a ^ (alt if i == 0 else 0))
            expected = self.cap if i == 0 and alt else 1
            assert self.read(x)[0] == expected
        assert self.encounter(x)
        return x

    def depth(self, x, limit=4):
        if not limit or not self.survives(x):
            return 0
        return 1+min(self.depth(self.move(x, a), limit-1) for a in range(2))


def optimal():
    for m in range(1, 51):
        for k in (6*m, 6*m+3):
            g = Graph(k)
            x = ((8 if k % 2 else 1)*g.Q-10)//9
            assert g.survives(x)
            word = [k % 2, 1-k % 2]+[1]*(k//2-1)
            for j, a in enumerate(word, 1):
                x = g.pair(x, a)
                assert 0 < g.read(x)[0] <= g.cap if j <= k//2 else x == 0
                if 2 <= j <= k//2:
                    assert 3*x+(g.Q >> (2*j)) == g.Q
    print("Replayed both optimal families for m = 1 through 50.")


def lifted():
    x = None
    for k in range(5, 301):
        g = Graph(k)
        # Solve the parity congruence directly, independently of the table.
        y = (-10*pow(9, -1, g.Q)) % g.Q
        assert x is None or x == y % (g.Q//2)
        x = y
        assert g.encounter(x) and g.survives(x) == (k % 3 == 0)
        if k % 3:
            for j in range(2-k % 2):
                assert g.read(y)[0] == 1
                y = g.pair(y, max(g.guard(y), g.read(y)[1]))
            assert g.read(y)[0] == 0
    print("Checked the extensions and the six cases through width 300.")


def compare(path):
    total, widths, cycles = Counter(), set(), Counter()
    for line in Path(path).read_text().splitlines():
        k = int(line.split()[0][2:])
        g = Graph(k)
        if "cycle vertex" in line:
            _, _, _, tag, start, nxt, end = line.split()
            alt, x = int(tag == "B"), int(start)
            assert g.survives(x) and g.move(x, alt) == x == int(nxt[5:])
            y = g.move(x, 1-alt)
            assert y == int(end[5:]) and not g.survives(y)
            cycles[tag] += 1
            continue
        assert k not in widths
        widths.add(k)
        row = {name: int(v) for name, v in re.findall(r'(\w+)=(\d+)', line)}
        hist = Counter({int(key[5:]): v for key, v in row.items() if key.startswith("depth")})
        assert sum(hist.values()) == row["survivors"]
        total.update(hist)
        if k <= 18:
            direct = Counter(g.depth(x) for x in range(g.Q) if g.encounter(x))
            direct.pop(0, None)
            assert direct == hist, (k, direct, hist)
        if "witness" in row:
            assert g.depth(row["witness"]) == 3
    assert widths == set(range(5, 55))
    assert total == {1: 27130209, 2: 214072, 3: 16} and cycles == {"A": 6, "B": 4}
    print("Checked full enumeration through 18, cycle exits, witnesses and totals.", total)


if __name__ == "__main__":
    args = sys.argv[1:]
    if not __debug__ or (args and (args[0] != "--replay" or len(args) > 2)):
        raise SystemExit("Use python3 -B claude-machines/audit_single.py [--replay [FILE]]")
    optimal()
    lifted()
    if not args:
        build(MODULES, THEOREMS, tuple(CHECKS))
    if len(args) == 2:
        compare(args[1])
