"""Independent check of PR 76 (memory needed to predict exit), bad-cop thread, 24 December 2026.

Run from the repository root.  Standard library only, about a minute.

    python3 -B claude/review/checks/exit_memory_review.py PATH/TO/small-machine-exit-memory.csv

It shares no code with experiments/SmallMachineExitMemory.py.
  1. The erasing control is written twice from the prose of the 20:22 UTC board entry: on base-four digits, and as a
     binary scanner whose first emitted bit is dropped.  The two agree on every input below 2^16.  The scanner's
     reachable states are listed and merged (Mealy minimization), which gives its size as a table.
  2. Exit is computed as the complement of the largest subset of [0, 2^n) that a tick maps into itself (backward
     propagation from the inputs that leave in one tick), not by following orbits.
  3. Row counts at every cut are compared with the CSV for widths 1 to 16 on shortcut Collatz, the erasing control and
     the five numbered tables, with ticks taken from claude/machines/show.py.
"""
import csv
import os
import sys
from collections import deque

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "..", ".."))
sys.path.insert(0, os.path.join(ROOT, "claude", "machines"))
from show import dec, step  # noqa: E402

TOP = 16


def erase_digits(x):
    d = []
    while x:
        d.append(x & 3)
        x >>= 2
    seps = [i for i, v in enumerate(d) if v == 3][:2]
    fields = [(0, seps[0] if seps else len(d))]
    if seps:
        fields.append((seps[0] + 1, seps[1] if len(seps) == 2 else len(d)))
    gone = []
    for lo, hi in fields:
        hit = next((i for i in range(lo, hi) if d[i]), None)
        gone.append(d[hit] if hit is not None else 0)
        if hit is not None:
            d[hit] = 0
    if len(seps) == 2 and gone[0] and gone[1] and gone[0] != gone[1]:
        d += [0] * (seps[1] + 2 - len(d))
        d[seps[1] + 1] |= 2
    return sum(v << (2 * i) for i, v in enumerate(d))


START = (0, 0, 0, 0, 0, 0)  # phase, field, first erased item, second erased item, saved low bit, pending high bit


def move(state, b):
    phase, field, r0, r1, low, pend = state
    if phase == 0:
        return (1, field, r0, r1, b, pend), pend
    digit, out, nxt = low + 2 * b, low, b
    if field < 2:
        if digit == 3:
            field += 1
        elif digit and not (r0, r1)[field]:
            r0, r1 = (digit, r1) if field == 0 else (r0, digit)
            out = nxt = 0
    elif field == 2:
        nxt = b | int(r0 != 0 and r1 != 0 and r0 != r1)
        field = 3
    return (0, field, r0, r1, 0, nxt), out


def erase_scanner(x):
    state, y, i = START, 0, 0
    while (x >> i) or i < x.bit_length() + 4:
        state, out = move(state, (x >> i) & 1)
        y |= out << i
        i += 1
    return y >> 1


def scanner_size():
    seen, todo = {START}, deque([START])
    while todo:
        s = todo.popleft()
        for b in (0, 1):
            t = move(s, b)[0]
            if t not in seen:
                seen.add(t)
                todo.append(t)
    for s in seen:  # on a zero tail every state falls silent within four steps
        t, outs = s, []
        for _ in range(8):
            t, o = move(t, 0)
            outs.append(o)
        assert not any(outs[4:]), s
    cls = {s: (move(s, 0)[1], move(s, 1)[1]) for s in seen}
    while True:
        new = {s: (cls[s], cls[move(s, 0)[0]], cls[move(s, 1)[0]]) for s in seen}
        if len(set(new.values())) == len(set(cls.values())):
            return len(seen), len(set(cls.values()))
        ids = {v: i for i, v in enumerate(sorted(set(new.values()), key=repr))}
        cls = {s: ids[new[s]] for s in seen}


def exit_table(f, n):
    size = 1 << n
    back = [[] for _ in range(size)]
    out = bytearray(size)
    todo = deque()
    for x in range(size):
        if f[x] >= size:
            out[x] = 1
            todo.append(x)
        else:
            back[f[x]].append(x)
    while todo:
        for w in back[todo.popleft()]:
            if not out[w]:
                out[w] = 1
                todo.append(w)
    return bytes(out)


def rows(table, n):
    return [len({table[p::1 << k] for p in range(1 << k)}) for k in range(n + 1)]


def main(path):
    reached, merged = scanner_size()
    for x in range(1 << TOP):
        assert erase_scanner(x) == erase_digits(x), x
    print(f"erasing control: digit rule = binary scanner with the first emission dropped, on every input below 2^{TOP}; "
          f"{reached} reachable states, {merged} after merging equivalent ones")
    for x in range(1 << TOP):  # every input settles within one tick per base-four digit
        y, t = x, 0
        while erase_digits(y) != y:
            y, t = erase_digits(y), t + 1
        assert t <= (x.bit_length() + 1) // 2, x
    print(f"erasing control: every input below 2^{TOP} reaches a fixed point within one tick per base-four digit")
    theirs = {(r["machine"], int(r["width"])): r for r in csv.DictReader(open(path))}
    ticks = {"T": [(3 * x + 1) // 2 if x & 1 else x // 2 for x in range(1 << TOP)],
             "erase": [erase_digits(x) for x in range(1 << TOP)]}
    for code in (29127, 29132, 315, 23649, 14252):
        T = dec(code, 3)
        ticks[str(code)] = [step(T, 3, x) for x in range(1 << TOP)]
    for name, f in ticks.items():
        bits = []
        for n in range(1, TOP + 1):
            table = exit_table(f, n)
            mine, row = rows(table, n), theirs[name, n]
            assert mine == [int(v) for v in row["rows_by_cut_0_to_width"].split()], (name, n)
            assert sum(table) == int(row["exit_seeds"]) and (max(mine) - 1).bit_length() == int(row["memory_bits"]), (name, n)
            bits.append((max(mine) - 1).bit_length())
        print(f"{name}: exit counts and row counts at every cut equal the CSV for widths 1 to {TOP}; bits at 8, 12, 16: "
              f"{bits[7]}, {bits[11]}, {bits[15]}")
    for n in range(4, TOP + 1):  # the equality restriction, built from the prose
        m, table = n // 4 - 1, exit_table(ticks["erase"], n)
        words = [sum((1 + (u >> i & 1)) << (2 * i) for i in range(m)) for u in range(1 << m)]
        top = 2 * m + 1 + (n % 4) // 2
        for u in words:
            for v in words:
                x = u | 3 << (2 * m) | v << (2 * m + 2) | 3 << (2 * top)
                assert x < 1 << n and table[x] == (u != v), (n, u, v)
    print(f"erasing control: on the inputs U 3 V (padding) 3 the orbit exits exactly when U differs from V, widths 4 to {TOP}")


if __name__ == "__main__":
    main(sys.argv[1])
