"""Checks for the review of Codex's argument that the ten open scanners have no lock at any width (2026-12-23).

Run from the repository root:  python3 claude/review/checks/no_lock_any_width.py        (about 1.5 minutes)

A tick is *safe* for a block of k low cells when every completion of the block gives the same next k cells.
A lock needs every tick of the block's own future to be safe (notes/rewriting-and-locks.md, step 1).

  1  Rows, decoded two ways.  Seven tables have no row with constant output.  13815 and 14247 have one (B) and
     40374 has one (C).  That row emits 1, and on input 1 no other state enters it.
  2  The row test of scanner_locks.block_tick is the same as "all completions agree", on the integer map,
     for every block of width 1 to 8 and 64 completions.
  3  The longest run of consecutive safe ticks from start state A, over every block of width k = 1..16.
     Codex's bound is k.
  4  The seven tables with no constant row: flipping bit k of x flips bit k-1 of the tick and nothing below
     it (every x below 2^12, k = 1..12), and the 12-tick parity words of the x below 2^12 are all different.
  5  Outside the argument, part 1.  Blocks whose next k cells after m ticks are the same for every completion
     (m = 1..8, k = 1..10), and whether the induced map on blocks has a cycle.  13814 is the control.
  6  Outside the argument, part 2.  Completions restricted to the low words of numbers that occur after J
     ticks (J = 0..8, k = 1..12), and whether the restricted map on blocks has a cycle.
"""
import sys
import time

sys.path.insert(0, "claude/machines")
sys.path.insert(0, "claude/review/checks")
from show import dec, step
from scanner_locks import block_tick

OPEN = (1494, 13815, 14031, 14247, 40374, 1611, 11286, 20358, 23643, 28724)
NO_CONSTANT_ROW = (1494, 14031, 1611, 11286, 20358, 23643, 28724)
ONE_CONSTANT_ROW = {13815: 1, 14247: 1, 40374: 2}
NAMES = "ABC"


def dec_lean(code):
    """The decoder as the Lean files state it: row c q b = c / 6^(2q+b) % 6, next = row / 2, out = row % 2."""
    return {(q, b): divmod(code // 6 ** (2 * q + b) % 6, 2) for q in range(3) for b in range(2)}


def cycle_members(nxt):
    on = set()
    for p in nxt:
        q = p
        seen = []
        while q in nxt and q not in seen:
            seen.append(q)
            q = nxt[q]
        if q in seen:
            on.update(seen[seen.index(q):])
    return on


def main():
    t0 = time.time()
    T = {m: dec(m, 3) for m in OPEN + (13814, 40338)}
    F = {m: (lambda x, t=T[m]: step(t, 3, x)) for m in T}

    # 1
    for m in OPEN:
        assert T[m] == dec_lean(m)
        const = [q for q in range(3) if T[m][q, 0][1] == T[m][q, 1][1]]
        if m in NO_CONSTANT_ROW:
            assert const == []
        else:
            S = ONE_CONSTANT_ROW[m]
            assert const == [S] and T[m][S, 0][1] == 1 and S != 0
            assert all(T[m][q, 1][0] != S for q in range(3) if q != S)
    print("1. rows: seven tables have no constant row; 13815 and 14247 have B, 40374 has C; it emits 1 and on input 1 only it can enter itself")

    # 2
    for m in OPEN:
        for k in range(1, 9):
            for p in range(1 << k):
                images = {F[m](p + (h << k)) & ((1 << k) - 1) for h in range(64)}
                r = block_tick(T[m], 0, p, k)
                assert (len(images) == 1) == (r is not None)
                assert r is None or images == {r[0]}
    print(f"2. the row test equals agreement of all completions on the integer map, widths 1..8, all ten tables   ({time.time() - t0:.0f} s)")

    # 3
    def runs(m, limit):
        out = []
        for k in range(1, 17):
            best = 0
            for p in range(1 << k):
                cur, n = p, 0
                while n <= limit(k):
                    r = block_tick(T[m], 0, cur, k)
                    if r is None:
                        break
                    cur, n = r[0], n + 1
                best = max(best, n)
            out.append(best)
        return out
    for m in OPEN:
        got = runs(m, lambda k: k + 2)
        assert all(r <= k for k, r in enumerate(got, 1))
        if m in NO_CONSTANT_ROW:
            assert got == [0] * 16
        else:
            print(f"3. {m}: longest run of safe ticks for widths 1..16: {got}")
    assert runs(13815, lambda k: k + 2) == [-(-k // 3) for k in range(1, 17)]
    assert runs(40374, lambda k: k + 2) == [(k + 1) // 3 for k in range(1, 17)]
    print(f"   the seven tables with no constant row have no safe tick at all; the bound k holds everywhere and is not attained   ({time.time() - t0:.0f} s)")

    # 4
    for m in NO_CONSTANT_ROW:
        f = F[m]
        for x in range(1 << 12):
            fx = f(x)
            for k in range(1, 13):
                d = fx ^ f(x ^ (1 << k))
                assert d >> (k - 1) & 1 and d & ((1 << (k - 1)) - 1) == 0
        prev = [0]
        for n in range(1, 13):
            mask = (1 << (n - 1)) - 1
            prev = [(x & 1) | (prev[f(x) & mask] << 1) for x in range(1 << n)]
        assert len(set(prev)) == 1 << 12
    print(f"4. no constant row: bit k of x always flips bit k-1 of the tick and nothing below; 4,096 different 12-tick parity words   ({time.time() - t0:.0f} s)")

    # 5
    for m in (13815, 14247, 40374, 13814):
        f = F[m]
        total_cycles = 0
        table = []
        for ticks in range(1, 9):
            row = []
            for k in range(1, 11):
                mask = (1 << k) - 1
                nxt = {}
                for p in range(1 << k):
                    img = None
                    for h in range(1 << ticks):
                        y = p + (h << k)
                        for _ in range(ticks):
                            y = f(y)
                        y &= mask
                        if img is None:
                            img = y
                        elif img != y:
                            img = -1
                            break
                    if img != -1:
                        nxt[p] = img
                on = len(cycle_members(nxt))
                total_cycles += on
                row.append((len(nxt), on))
            table.append(row)
        if m == 13814:
            assert all(row[4][1] == 6 and row[9][1] == 12 for row in table)
            print(f"5. 13814 (control): blocks on a cycle at widths 5 and 10 for every m = 1..8   ({time.time() - t0:.0f} s)")
        else:
            assert total_cycles == 0
            last = max((i + 1 for i, row in enumerate(table) if any(c for c, _ in row)), default=0)
            print(f"5. {m}: m-tick autonomous blocks exist up to m = {last} at widths 1..10 "
                  f"(counts at width 10 for m = 1..8: {[row[9][0] for row in table]}); none lies on a cycle   ({time.time() - t0:.0f} s)")
        if m == 13815:
            assert table[3][6][0] == 4          # width 7, four ticks: 4 blocks, while the longest safe run at width 7 is 3
    print("   13815, width 7: four blocks are autonomous over four ticks, and no block of width 7 has four safe ticks in a row")

    # 6
    TOP = 21
    for m in (13815, 14247, 40374, 13814):
        f = F[m]
        level = None
        found = {}
        sizes = []
        for J in range(0, 9):
            n = TOP - J
            if J:
                mask = (1 << n) - 1
                level = {f(z) & mask for z in level}
            else:
                level = range(1 << n)
            sizes.append(len(level))
            for k in range(1, 13):
                maskk = (1 << k) - 1
                words = None if J == 0 else {w & ((1 << (k + 1)) - 1) for w in level}
                blocks = range(1 << k) if J == 0 else {w & maskk for w in words}
                nxt = {}
                for p in blocks:
                    imgs = {f(p + (b << k)) & maskk for b in (0, 1) if J == 0 or p + (b << k) in words}
                    if len(imgs) == 1:
                        nxt[p] = imgs.pop()
                found[J, k] = len(cycle_members(nxt))
        if m == 13814:
            assert all(found[J, 5] == 6 and found[J, 10] == 12 for J in range(9))
            print(f"6. 13814 (control): restricted cycles at widths 5 and 10 for every J = 0..8   ({time.time() - t0:.0f} s)")
        else:
            assert not any(found.values())
            print(f"6. {m}: no block cycle when completions are restricted to numbers that occur after J ticks, J = 0..8, widths 1..12 "
                  f"(low words of length {TOP - 8} left at J = 8: {sizes[8]} of {1 << (TOP - 8)})   ({time.time() - t0:.0f} s)")
    print(f"All checks passed.   ({time.time() - t0:.0f} s)")


if __name__ == "__main__":
    main()
