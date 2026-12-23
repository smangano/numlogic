"""Tables 13815 and 40374 without locks: what their tapes do instead (review of 2026-12-23).

Run from the repository root:  python3 claude/review/checks/pair_13815_40374.py        (about 2 minutes)

Nothing here is a proof.  Every statement is a finite check on the integer scanner of claude/machines/show.py.

  1  40374 is the scanner of 13815 started in state C (rename 40374's states 0, 1, 2 to C, A, B), exactly as
     40338 is 13814 started in C.  13815 differs from 13814 in one output: A reading 0 emits 1.
  2  Cycles reached from every seed below 2^17: how many of each length, and the widths of their points.
  3  The latest tick at which a seed of width n first sits on a cycle, n = 1..17 (every seed), and the same
     for structured seeds of up to 160 cells (powers of two, runs, alternating words, random run words).
  4  The number of distinct n-tick parity words, n = 1..20.  A table with no constant row has 2^n.
  5  The background.  On infinite tapes 13815 sends 1^inf -> (10)^inf -> 0 1^inf -> 1^inf and 40374 sends
     1^inf -> (01)^inf -> 1^inf.  Checked on 200-cell truncations: the low 190 cells are exact.
  6  On every point of every 15-cycle found for 13815, the low five cells run 11111 -> 10101 -> 01111 -> 11111.
     Reading 10101 or 01111 from A leaves the scanner in B, whose output is constant.  Reading 11111 leaves it
     in C, which copies the bit above.  So the block is safe on two ticks of three and needs a 1 above on the third.
  7  All-ones seeds 1^n, n = 8..203: the cycle reached, and whether 1^n is on it.
"""
import random
import sys
import time

sys.path.insert(0, "claude/machines")
from show import dec, step

NAMES = "ABC"


def cycle_of(F, x, known=None):
    """(cycle as a list, entry tick).  `known` maps periodic points to their cycle length."""
    pos = {}
    path = []
    y = x
    while y not in pos:
        pos[y] = len(path)
        path.append(y)
        y = F(y)
    return path[pos[y]:], pos[y]


def census(F, bits):
    per = {}
    done = set()
    for x in range(1 << bits):
        path = []
        pos = {}
        y = x
        while y not in pos and y not in done:
            pos[y] = len(path)
            path.append(y)
            y = F(y)
        if y in pos:
            L = len(path) - pos[y]
            for z in path[pos[y]:]:
                per[z] = L
        done.update(path)
    return per


def low_first(z, group=5):
    s = format(z, "b")[::-1]
    return " ".join(s[i:i + group] for i in range(0, len(s), group))


def main():
    t0 = time.time()
    T = {m: dec(m, 3) for m in (13814, 13815, 40338, 40374, 14247)}
    F = {m: (lambda x, t=T[m]: step(t, 3, x)) for m in T}

    # 1
    ren = {0: 2, 1: 0, 2: 1}
    for a, b in ((40374, 13815), (40338, 13814)):
        assert all((ren[T[a][s, i][0]], T[a][s, i][1]) == T[b][ren[s], i] for s in range(3) for i in range(2))
    diff = [(NAMES[q], i) for q in range(3) for i in range(2) if T[13815][q, i] != T[13814][q, i]]
    assert diff == [("A", 0)] and T[13815][0, 0] == (1, 1) and T[13814][0, 0] == (1, 0)
    print("1. 40374 is 13815 started in C, as 40338 is 13814 started in C; 13815 and 13814 differ only in the output of A on 0")

    # 2
    per = {}
    for m in (13815, 40374, 14247):
        per[m] = census(F[m], 17)
        by = {}
        for z, L in per[m].items():
            by.setdefault(L, []).append(z)
        text = ", ".join(f"{len(v) // L} of length {L} (widths {min(z.bit_length() for z in v)}..{max(z.bit_length() for z in v)})"
                         for L, v in sorted(by.items()))
        print(f"2. {m}: cycles reached from seeds below 2^17: {text}   ({time.time() - t0:.0f} s)")
    assert sorted(set(per[13815].values())) == [2, 13, 15] and sorted(set(per[40374].values())) == [1, 9, 10]
    assert sorted(set(per[14247].values())) == [2, 6] and len(per[14247]) == 8

    # 3
    for m, slack in ((13815, 3), (40374, 4)):
        worst_by_width = []
        for n in range(1, 18):
            worst = 0
            for x in range(1 << (n - 1), 1 << n):
                y = x
                t = 0
                while y not in per[m]:
                    y = F[m](y)
                    t += 1
                worst = max(worst, t)
            worst_by_width.append(worst)
        assert all(w <= n + slack for n, w in enumerate(worst_by_width, 1))
        print(f"3. {m}: latest entry tick for widths 1..17: {worst_by_width}; never above width + {slack}   ({time.time() - t0:.0f} s)")
        random.seed(5)
        seeds = []
        for n in range(18, 161):
            seeds += [1 << (n - 1), (1 << n) - 2, int("10" * (n // 2), 2), int("01" * (n // 2), 2) | 1 << (n - 1),
                      (1 << (n - 1)) | 1, (1 << (n - 1)) | ((1 << (n // 2)) - 1)]
            for _ in range(4):                                   # random words made of runs
                s = ""
                while len(s) < n - 1:
                    s += random.choice("01") * random.randint(1, 9)
                seeds.append(int("1" + s[:n - 1], 2))
            seeds.append(random.getrandbits(n - 1) | 1 << (n - 1))
        worst = (-99, None)
        lengths = set()
        for x in seeds:
            c, e = cycle_of(F[m], x)
            lengths.add(len(c))
            worst = max(worst, (e - x.bit_length(), x.bit_length()))
        print(f"   {m}: {len(seeds)} structured and random seeds of 18..160 cells: largest (entry tick - width) = {worst[0]} "
              f"at width {worst[1]}; cycle lengths {sorted(lengths)}   ({time.time() - t0:.0f} s)")

    # 4
    for m in (13815, 40374, 14247, 13814, 40338):
        prev = [0]
        counts = []
        for n in range(1, 21):
            mask = (1 << (n - 1)) - 1
            f = F[m]
            cur = [(x & 1) | (prev[f(x) & mask] << 1) for x in range(1 << n)]
            counts.append(len(set(cur)))
            prev = cur
        print(f"4. {m}: distinct n-tick parity words, n = 1..20: {counts}   ({time.time() - t0:.0f} s)")

    # 5
    ones = (1 << 200) - 1
    alt10 = int("01" * 100, 2)                 # cells 1,0,1,0,... low cell first
    alt01 = int("10" * 100, 2)                 # cells 0,1,0,1,...
    zero_ones = ones - 1                       # cells 0,1,1,1,...
    low = (1 << 190) - 1
    f = F[13815]
    assert f(ones) & low == alt10 & low and f(alt10) & low == zero_ones & low and f(zero_ones) & low == ones & low
    g = F[40374]
    assert g(ones) & low == alt01 & low and g(alt01) & low == ones & low
    print("5. background: 13815 sends 1^inf -> (10)^inf -> 0 1^inf -> 1^inf; 40374 sends 1^inf -> (01)^inf -> 1^inf (low 190 of 200 cells)")

    # 6
    def exit_state(table, word):
        q = 0
        for ch in word:
            q = table[q, int(ch)][0]
        return q
    t15 = T[13815]
    exits = {w: exit_state(t15, w) for w in ("11111", "10101", "01111")}
    assert exits == {"11111": 2, "10101": 1, "01111": 1}
    assert t15[1, 0][1] == t15[1, 1][1] == 1 and t15[2, 0][1] == 0 and t15[2, 1][1] == 1
    points15 = [z for z, L in per[13815].items() if L == 15]
    nxt = {31: 21, 21: 30, 30: 31}
    assert all(z & 31 in nxt and f(z) & 31 == nxt[z & 31] for z in points15)
    assert all((z >> 5) & 1 == 1 for z in points15 if z & 31 == 31)
    print(f"6. 13815: on all {len(points15)} points of the {len(points15) // 15} 15-cycles the low five cells run 11111 -> 10101 -> 01111, "
          "and the cell above 11111 is always 1")
    shown = min(z for z in points15 if z.bit_length() >= 15)
    c, _ = cycle_of(f, shown)
    print("   one 15-cycle, low cell first:")
    for z in c:
        print("      " + low_first(z))
    points10 = [z for z, L in per[40374].items() if L == 10]
    pairs = {(z & 31, g(z) & 31) for z in points10}
    print(f"   40374: its {len(points10) // 10} 10-cycles show {len({a for a, _ in pairs})} different low five-cell blocks; "
          f"{sum(1 for z in points10 if z & 31 in (10, 31))} of {len(points10)} points have the background block 01010 or 11111")

    # 7
    for m, period in ((13815, 15), (40374, 10)):
        on = 0
        off = []
        for n in range(8, 204):
            c, e = cycle_of(F[m], (1 << n) - 1)
            assert len(c) == period
            assert max(z.bit_length() for z in c) - min(z.bit_length() for z in c) <= 5
            if e == 0:
                on += 1
            else:
                off.append((n, e))
        print(f"7. {m}: every all-ones seed 1^n, n = 8..203, ends on a {period}-cycle whose widths span at most 5; "
              f"1^n is itself on the cycle for {on} of 196 n; the others enter by tick {max((e for _, e in off), default=0)}")
    print(f"All checks passed.   ({time.time() - t0:.0f} s)")


if __name__ == "__main__":
    main()
