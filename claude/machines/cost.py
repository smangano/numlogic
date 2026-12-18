"""Construct weighted cost certificates for three-state machines.

Run python3 claude/machines/cost.py --lean > lean/SmallMachineCostCases.lean.
The weights are search results. This script builds and checks the finite
credit graph from them. SmallMachineCost.lean proves the graph criterion.
"""
import argparse
from collections import deque
from itertools import product

from show import dec


# Code, skipped ticks j, comparison length k, extra wires n, then the
# regular, first-window and final-window charges. An empty list means
# zero charge. Window bits appear in reading order, oldest first.
RULES = [
    (1617, 1, 2, 0, [6, 1, 1, 2], [], [0, 1, 0, 1]),
    (1710, 0, 2, 0, [3, 1, 3, 1], [], []),
    (2457, 0, 1, 0, [2, 1], [], []),
    (5016, 0, 2, 0, [1, 1, 1, 1, 1, 3, 1, 1], [], []),
    (5817, 1, 1, 0, [2, 1, 1, 1], [2, 2, 0, 2], []),
    (5829, 0, 2, 1, [2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 2, 2, 2, 6, 3], [6, 2, 6, 6, 0, 0, 14, 8, 4, 6, 6, 6, 12, 6, 0, 4], [0, 8, 6, 6, 4, 8, 6, 10, 2, 8, 6, 6, 4, 8, 4, 10]),
    (8097, 1, 2, 0, [4, 1, 2, 1], [], [0, 2, 0, 2]),
    (9387, 0, 2, 0, [5, 8, 2, 2, 2, 2, 4, 2], [], [4, 0, 4, 4, 4, 6, 4, 6]),
    (9393, 1, 1, 0, [2, 2, 1, 1], [], []),
    (9486, 0, 2, 0, [3, 1, 3, 1], [], []),
    (10011, 2, 1, 0, [2, 1, 1, 1], [], [0, 1, 0, 1]),
    (10251, 0, 1, 0, [2, 2, 1, 1, 1, 1, 2, 1], [], [1, 1, 1, 0, 1, 1, 1, 1]),
    (12798, 0, 2, 0, [2, 1, 3, 1], [], []),
    (13161, 2, 2, 0, [4, 3, 3, 4], [0, 0, 6, 4], []),
    (13389, 0, 2, 0, [2, 1, 3, 1], [], []),
    (13803, 0, 1, 0, [2, 1], [], []),
    (13821, 0, 2, 0, [2, 1, 2, 1], [], []),
    (14037, 0, 2, 0, [2, 1, 2, 1], [], [4, 0, 4, 0]),
    (14253, 0, 2, 0, [3, 1, 3, 1], [], []),
    (16953, 0, 2, 0, [1, 1, 1, 1, 1, 3, 1, 1], [], []),
    (18126, 0, 1, 0, [2, 2, 1, 1, 1, 1, 2, 1], [], [1, 1, 1, 0, 1, 1, 1, 1]),
    (20574, 0, 2, 0, [6, 1, 1, 2], [], []),
    (21159, 1, 1, 1, [2, 2, 2, 2, 2, 4, 2, 3], [3, 5, 6, 1, 3, 3, 2, 4], []),
    (24501, 1, 1, 0, [1, 1, 1, 3], [3, 3, 2, 1], [0, 1, 0, 1]),
    (24945, 0, 2, 0, [3, 3, 1, 1], [], [0, 1, 0, 1]),
    (25038, 0, 2, 0, [3, 3, 1, 1], [], []),
    (25563, 0, 2, 1, [2, 2, 2, 2, 2, 4, 2, 6, 2, 2, 2, 2, 2, 2, 2, 3], [3, 9, 9, 9, 0, 0, 0, 0, 9, 9, 9, 9, 4, 9, 15, 14], [0, 8, 6, 6, 4, 8, 4, 6, 2, 8, 6, 6, 2, 8, 4, 6]),
    (25785, 0, 1, 0, [2, 1], [], []),
    (25791, 0, 2, 0, [2, 3, 1, 1], [], []),
    (25797, 0, 2, 0, [2, 1, 3, 1], [], []),
    (25809, 0, 2, 0, [3, 3, 1, 1], [], []),
    (27054, 2, 2, 0, [4, 2, 1, 1], [4, 6, 3, 1], []),
    (28713, 0, 2, 0, [5, 8, 2, 4, 2, 2, 2, 2], [22, 20, 0, 0, 15, 16, 13, 15], [0, 3, 7, 5, 5, 9, 5, 7]),
    (28923, 0, 2, 0, [6, 1, 1, 2], [], []),
    (28928, 1, 2, 0, [4, 2, 1, 1], [0, 0, 2, 0], []),
    (28929, 1, 1, 0, [2, 2, 1, 1], [], []),
    (28941, 0, 2, 0, [3, 1, 3, 1], [], []),
    (32808, 0, 2, 2, [2, 2, 2, 2, 2, 4, 2, 6, 2, 2, 2, 2, 2, 2, 2, 3], [8, 8, 8, 8, 10, 8, 2, 8, 8, 2, 0, 8, 2, 2, 8, 8], [0, 8, 6, 6, 4, 8, 4, 6, 2, 8, 6, 6, 2, 8, 4, 6]),
    (33672, 0, 1, 0, [1, 1, 2, 1, 1, 2, 1, 4], [], [0, 3, 1, 2, 0, 3, 1, 2]),
    (38985, 1, 1, 0, [1, 1, 1, 2], [2, 0, 2, 2], []),
    (39417, 0, 2, 0, [1, 1, 1, 3], [], []),
    (39633, 0, 2, 0, [1, 1, 1, 3], [], []),
    (40590, 0, 2, 0, [3, 1, 2, 1], [], []),
    (41238, 0, 3, 0, [2, 2, 1, 1], [], []),
    (41337, 0, 1, 0, [2, 1], [], []),
    (42600, 0, 1, 0, [1, 1, 1, 2], [], []),
]


def feed(table, states, b):
    result = []
    for q in states:
        q, b = table[q, b]
        result.append(q)
    return tuple(result), b


def scan(table, states, x):
    result = 0
    for i in range(x.bit_length() + 2*len(states)):
        states, b = feed(table, states, (x >> i) & 1)
        result |= b << i
    return result


def nonzero(table, j):
    """First-stack states from which no finite input produces zero."""
    states = {s for s in product(range(3), repeat=j) if scan(table, s, 0)}
    while True:
        subset = {s for s in states
                  if all(b or t in states for t, b in
                         (feed(table, s, d) for d in (0, 1)))}
        if subset == states:
            return states
        states = subset


def certificate(rule):
    code, j, k, n, w, first, last = rule
    table = dec(code, 3)
    m = len(w)
    root = 1 if first else m
    bad = nonzero(table, j)

    def advance(state, b):
        # A sentinel reaches m when the first window is complete.
        v = 2*state + b
        return (v if v < m else m + v % m,
                w[v % m] + (first[v % m] if first and m <= v < 2*m else 0))

    def cost(state, x):
        total = 0
        while x:
            state, charge = advance(state, x % 2)
            total += charge
            x //= 2
        return total + (last[state % m] if last else 0)

    # Read j+k low input bits. The resulting k earlier-iterate bits
    # fund the initial credit and start the second stack of k layers.
    credit = {}
    for p in range(1 << (j+k)):
        a = b = ()
        paid = 0
        x = root
        for i in range(j):
            a, _ = feed(table, a+(0,), (p >> i) & 1)
        for i in range(j, j+k):
            a, y = feed(table, a, (p >> i) & 1)
            x, charge = advance(x, y)
            paid += charge
            b, _ = feed(table, b+(0,), y)
        s = a, b, x, root, n
        credit[s] = min(credit.get(s, paid), paid)

    # Take the smallest credit over every path to each state.
    todo = deque(credit)
    while todo:
        s = a, b, x, z, left = todo.popleft()
        z0, charge0 = advance(z, 0)
        if cost(z, 0) > charge0 + cost(z0, 0):
            raise ValueError(f"{code}: padding decreases cost at {s}")
        for d in (0, 1):
            aa, y = feed(table, a, d)
            bb, out = feed(table, b, y)
            xx, inc = advance(x, y)
            zz, dec_cost = advance(z, out)
            t = aa, bb, xx, zz, max(0, left-1)
            bound = credit[s] + inc - dec_cost
            if bound < 0:
                raise ValueError(f"{code}: insufficient credit at {s}")
            if t not in credit or bound < credit[t]:
                credit[t] = bound
                todo.append(t)
            if not left and y and aa not in bad:
                if cost(z, scan(table, b, 1)) > cost(x, 1) + credit[s]:
                    raise ValueError(f"{code}: final wire at {s}")
    return rule, root, sorted(map(list, bad)), credit


def lean(data):
    print("""import SmallMachineCost

/- Generated by claude/machines/cost.py --lean. -/
namespace SmallMachineCost
open SmallMachineBound

def witnesses : List Cert := [""")
    rows = []
    for (c, j, k, n, w, first, last), root, bad, credit in data:
        items = [f"⟨{list(a)}, {list(b)}, {x}, {z}, {left}, {v}⟩"
                 for (a, b, x, z, left), v in credit.items()]
        parts = [", ".join(items[i:i+2]) for i in range(0, len(items), 2)]
        rows.append(f"  ⟨{c}, {j}, {k}, {n}, ⟨{len(w)}, {root}, {w}, {first}, {last}⟩, "
                    f"{bad}, [\n    " + ",\n    ".join(parts) + "]⟩")
    print(",\n".join(rows) + "]")
    print("""
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem checked : ∀ d ∈ witnesses, Valid d := by decide +kernel

theorem every_code {c : Nat} (mem : c ∈ witnesses.map Cert.c) : Cycles c := by
  obtain ⟨d,hm,rfl⟩ := List.mem_map.mp mem
  exact (checked d hm).cycles

end SmallMachineCost""")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    rows = [certificate(r) for r in RULES]
    if args.lean:
        lean(rows)
    else:
        for (c, j, k, n, *_), _, _, tab in rows:
            print(c, j, k, n, len(tab))
        print(len(rows), "cost certificates")
