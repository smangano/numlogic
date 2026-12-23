"""Finite checks behind the Lean proof that every orbit of table 40338 repeats.

From the repository root run python3 -B experiments/SmallMachine40338Windows.py.
Add --write-table to print the two label lists used in lean/SmallMachine40338Wait.lean.

Every item is an experiment on a finite range or a finite table. The proof is the Lean
development lean/SmallMachine40338*.lean. Items 4, 6 and 7 are the same finite tables
that Lean decides in its kernel. Items 1, 2, 3, 5 and 8 are sample checks of statements
that Lean proves for all inputs.
"""
import argparse
import pathlib
import re

ROOT = pathlib.Path(__file__).resolve().parents[1]


def rows(code):
    """Next state and output for each state and input bit, as in SmallMachineSlow.lean."""
    return {(s, b): divmod(code // 6 ** (2 * s + b) % 6, 2) for s in range(3) for b in range(2)}


T13, T40 = rows(13814), rows(40338)


def scan(table, state, x):
    out, j = 0, 0
    while x:
        state, bit = table[state, x & 1]
        out |= bit << j
        x >>= 1
        j += 1
    first, b0 = table[state, 0]
    return out | (b0 | table[first, 0][1] << 1) << j


def F(x):
    """Tick of 13814."""
    return scan(T13, 0, x) >> 1


def R(x):
    """Tick of 40338."""
    return scan(T40, 0, x) >> 1


Q, P, V, W = [0, 1], [2, 1], [5, 2], [3, 5]


def G(i, u):
    return F(u ^ Q[i])


def step(p):
    return 1 - p[0], G(*p)


def wire(p, j):
    return p[1] >> j & 1


def at_cell(p, j):
    s = Q[p[0]]
    for k in range(j):
        s = T13[s, wire(p, k)][0]
    return s


def height(p):
    b = 0
    while (p[0] + b) % 2 == 0 or wire(p, b):
        b += 1
    return b


def defect(p):
    k, u, total = p[0], p[1], 0
    while u:
        if u & 1:
            k = 1 - k
        else:
            total += k
            k = 1
        u >>= 1
    return total


def labels():
    """Countdown to an extension, then the length of the longest surviving history."""
    succ = {(i, r): {(1 - i, G(i, r + 64 * b) % 64) for b in range(2)} for i in range(2) for r in range(64)}
    rank = {v: 0 for v in succ if v[1] % 8 in (V[v[0]], W[v[0]])}
    while True:
        new = {v: 1 + max(rank[s] for s in succ[v]) for v in succ
               if v not in rank and all(s in rank for s in succ[v])}
        if not new:
            break
        rank.update(new)
    assert max(rank.values()) == 7
    live = [v for v in succ if v not in rank]
    level = dict.fromkeys(live, 0)
    for _ in range(8):
        level = {v: min(8, 1 + max((level[p] for p in live if v in succ[p]), default=-1)) for v in live}
    assert sorted(set(level.values())) == [0, 1, 2, 3, 4, 5, 8]
    assert sorted(v for v in live if level[v] == 8) == [(0, 0), (0, 1), (1, 0), (1, 1)]
    return [[rank[i, r] if (i, r) in rank else 8 + min(level[i, r], 6) for r in range(64)] for i in range(2)]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write-table", action="store_true")
    args = parser.parse_args()
    n = 1 << 14

    # 1  the renaming and the two identities
    ren = {0: 2, 1: 0, 2: 1}
    assert all(T40[s, b] == (next(k for k in ren if ren[k] == T13[ren[s], b][0]), T13[ren[s], b][1])
               for s in range(3) for b in range(2))
    for y in range(n):
        assert R(2 * y) == 2 * R(y) + y % 2 and R(2 * y + 1) == 2 * F(y)
    print(f"1. R(2y) = 2R(y) + (y mod 2) and R(2y+1) = 2F(y) for y < {n}")

    # 2  base and block identities
    for u in range(n):
        for i in range(2):
            assert R(P[i] + 4 * u) == P[1 - i] + 4 * G(i, u)
            assert G(i, V[i] + 8 * u) == V[1 - i] + 8 * G(i, u)
            assert G(i, W[i] + 8 * u) == W[1 - i] + 8 * G(1 - i, u)
    print(f"2. base, V and W identities for u < {n}")

    # 3  defect, barrier motion and the height of a restored W
    events = 0
    for i in range(2):
        for u in range(n):
            p, r = (i, u), step((i, u))
            b = height(p)
            assert defect(r) <= defect(p) and at_cell(p, b) in (1, 2)
            assert defect((i, V[i] + 8 * u)) == defect(p) + 1
            assert defect((1 - i, W[1 - i] + 8 * u)) == defect(p)
            assert height((1 - i, W[1 - i] + 8 * u)) >= 3 + b
            if at_cell(p, b) == 2:
                assert height(r) == b - 1
            elif u >> b == 0 or wire(p, b + 1):
                assert height(r) == b + 1
            else:
                events += 1
                assert defect(r) + 2 <= defect(p)
    print(f"3. defect and barrier rules on 2 x {n} pairs, with {events} exceptional events")

    # 4  reference word and the reduced walk (the tables Lean decides)
    ref = lambda i: (i, W[i] + 8 * W[1 - i])
    ref_bit = lambda i, j: wire(ref(i), j % 6)
    ref_state = lambda i, j: at_cell(ref(i), j % 6)
    for i in range(2):
        for t in range(6):
            assert ref_state(i, t + 1) == T13[ref_state(i, t), ref_bit(i, t)][0]
            assert ref_bit(1 - i, t) == T13[ref_state(i, t + 1), ref_bit(i, t + 1)][1]
            assert (i + t) % 2 == 0 or (ref_bit(i, t) == 1 and ref_state(i, t) in (1, 2))

    def move(d, s):
        i, h, g = s
        a = ref_state(i, h % 6)
        arrival = a if g == 0 else (2 if a == 1 else 1)
        return (1 - i, h - 1, 0) if arrival == 2 else (1 - i, h + 1, g if d else 1 - g)

    def walk(d, s, t):
        for _ in range(t):
            s = move(d, s)
        return s

    cases = [(d, (i, r, g)) for d in range(2) for i in range(2) for r in range(6) for g in range(2) if (i + r) % 2]
    assert len(cases) == 24 and all(walk(d, s, 8) == walk(d, s, 4) for d, s in cases)
    assert not all(walk(d, s, 7) == walk(d, s, 3) for d, s in cases)
    print("4. reference word 110 101 / 101 110 and the 24-state walk: ticks 8 and 4 agree, 7 and 3 do not")

    # 5  wait until the first extension or exact ending
    worst = 0
    for i in range(2):
        for u in range(n):
            p, t = (i, u), 0
            while not (p[1] < 2 or p[1] % 8 in (V[p[0]], W[p[0]])):
                p, t = step(p), t + 1
            assert t <= u.bit_length() + 13
            worst = max(worst, t - u.bit_length())
    print(f"5. first event by width + 13 for u < {n} (largest excess observed {worst})")

    # 6  window labels
    table = labels()
    for i in range(2):
        for x in range(128):
            r, a, b = x % 64, table[i][x % 64], table[1 - i][G(i, x) % 64]
            assert a or r % 8 in (V[i], W[i])
            assert not 0 < a <= 7 or b < a
            assert not (a > 7 and b > 7) or min(14, a + 1) <= b
            assert a < 14 or r < 2
    if args.write_table:
        for i in range(2):
            print(f"def table{i} : List Nat :=\n  {table[i]}")
    text = (ROOT / "lean" / "SmallMachine40338Wait.lean").read_text()
    lean = [eval(m) for m in re.findall(r"def table\d : List Nat :=\s*(\[[^\]]*\])", text)]
    assert lean == table
    print("6. 128 window labels satisfy the four local rules and equal the Lean lists")

    # 7  exact endings
    for i in range(2):
        for u in range(2):
            p = (i, u)
            assert step(step(step(step(p)))) == p != step(step(p))
    print("7. the four exact endings return after four ticks and not after two")

    # 8  census
    periods, latest = {}, 0
    for x in range(1 << 16):
        seen, y, t = {}, x, 0
        while y not in seen:
            seen[y] = t
            y, t = R(y), t + 1
        periods[t - seen[y]] = periods.get(t - seen[y], 0) + 1
        latest = max(latest, seen[y])
    assert periods == {1: 2, 4: 65534}
    print(f"8. seeds below 2^16: 0 and 3 end at 0, all others enter a 4-cycle, the latest at tick {latest}")
    print("All checks passed.")


if __name__ == "__main__":
    main()
