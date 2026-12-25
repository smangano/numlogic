"""Checks on a log of qmerge.c run with the "word" option (notes/1494-columns.md, Section 11).

    python3 -B qmerge_check.py qmerge-1494.log          (about 1 min)

1. For lengths up to 46 the longest stay and the number of words must equal the plain enumeration (qstay-rule.log).
2. Every champion word in the log is replayed with qword.py (no merging): gap rule, and the stay must be the logged one.
3. For every champion, the row left above the bottom at the first start of a period after the word is used up is a
   real row.  Its stay on Q is measured by plain ticks of the machine and must equal the stay of the word minus the
   ticks already spent.  The same row one or more periods later is again a real row.  The best such row for each
   width is a lower bound for real inputs of that width.
4. If the log was made with the fourth argument ("detail"): the numbers of cases and of words alive at the whole
   periods, and the two longest stays, are compared with the review thread's independent plain enumerations in
   claude/review/checks/qshare (qclass-37-46.log: rows and words for 37 to 46 letters; qhist-12-45.log: every stay
   for 12 to 45 letters).  Then the distance between the two longest stays is listed for every length.
"""
import re, sys, os
from qword import stay, gap_rule, OUT
PER = "SGGSGGSGGGSGGGSGGG"
HERE = os.path.dirname(os.path.abspath(__file__))


def tick(x):
    q = y = i = 0
    n = x.bit_length()
    while i < n or q:
        b = (x >> i) & 1
        o = b if q == 0 else 1 - b
        y |= o << i
        q = 0 if o == 0 else (q + 1) % 3
        i += 1
    return y >> 1


def real_stay(x):
    k = peak = 0
    n = x.bit_length()
    while True:
        y = tick(x)
        if ("G" if y.bit_length() > x.bit_length() else "S") != PER[k % 18]:
            return k, peak
        x, k = y, k + 1
        peak = max(peak, x.bit_length() - n)


def row_at_period_start(word):
    """the row above the bottom just before word tick t, for the first t >= len(word) with t + 1 divisible by 18"""
    bit = {}
    t = 0
    while True:
        col = 0 if t < len(word) else t - len(word) + 1
        if t >= len(word) and (t + 1) % 18 == 0:
            hi = max([c for c in bit if bit[c]], default=col - 1)
            return t, sum(bit.get(col + p, 0) << p for p in range(hi - col + 1))
        x = word[t] if t < len(word) else 'A'
        hi = max([c for c in bit if bit[c]], default=-1)
        while True:
            b = bit.get(col, 0)
            y = OUT[(b, x)]
            if x != 'A':
                bit[col] = b ^ 1
            x = y
            col += 1
            if x == 'A' and col > hi:
                break
        t += 1


def main():
    enum = {}
    for line in open(os.path.join(HERE, "qstay-rule.log")):
        m = re.match(r"W +(\d+) +survivors +(\d+) +longest stay +(\d+)", line)
        if m:
            enum[int(m.group(1))] = (int(m.group(2)), int(m.group(3)))
    exact = {}
    for line in open(os.path.join(HERE, "qwidth-1494.log")):
        m = re.match(r"width (\d+): followed for (\d+) ticks", line)
        if m:
            exact[int(m.group(1))] = int(m.group(2))
    rows = []
    for line in open(sys.argv[1]):
        m = re.match(r"W +(\d+) +classes +(\d+) +words ([0-9.e+]+) .*longest stay (\d+) .*word ([ABC]+)", line)
        if m:
            rows.append((int(m.group(1)), int(m.group(2)), float(m.group(3)), int(m.group(4)), m.group(5)))
    bad = [W for W, c, words, L, w in rows if W in enum and (enum[W][1] != L or enum[W][0] != words)]
    print(f"lengths in the log: {rows[0][0]} to {rows[-1][0]}; compared with the enumeration: "
          f"{sum(1 for r in rows if r[0] in enum)}, disagreements: {bad}")
    bad = [W for W, c, words, L, w in rows if len(w) != W or not gap_rule(w) or stay(w)[0] + 1 != L]
    print(f"champion words replayed without merging: {len(rows)}, mismatches: {bad}")
    lower, bad, short = {}, [], 0
    for W, c, words, L, w in rows:
        t, x = row_at_period_start(w)
        r, peak = real_stay(x)
        if L <= t + 1:                                # the stay ends before a period starts after the word
            short += 1
            continue
        if r != L - (t + 1):
            bad.append(W)
        while r > 0:                                  # the same row one period later is a real row too
            m = x.bit_length()
            if r > lower.get(m, (0,))[0]:
                lower[m] = (r, real_stay(x)[1], x, W)
            for _ in range(18):
                x = tick(x)
            r -= 18
    print(f"real rows behind the champions, stay measured by plain ticks: {len(rows) - short}, mismatches: {bad} "
          f"({short} short words end their stay before that row exists)")
    over = [m for m in lower if m in exact and lower[m][0] > exact[m]]
    print(f"widths where such a row beats the exact maximum of the solver (must be none): {over}")
    best = max(lower.values())
    print(f"longest stay of a real row found this way: {best[0]} ticks, width {best[2].bit_length()}, "
          f"peak gain {best[1]}, input {hex(best[2])} (from a word of {best[3]} letters)")
    print("real rows of more than 59 bits (above the solver's range) that stay at least 140 ticks:")
    for m in sorted(lower):
        r, peak, x, W = lower[m]
        if m not in exact and r >= 140:
            print(f"  width {m}: {r} ticks = {r / m:.2f} per bit, peak gain {peak}, {hex(x)}")
    r, W, L = max((L / W, W, L) for W, c, words, L, w in rows if W >= 12)
    print(f"largest stay per letter: {L}/{W} = {r:.2f}")
    detail(sys.argv[1])


def detail(path):
    mine = {}
    for line in open(path):
        m = re.match(r"W +(\d+) .*longest stay (\d+) .*next longest (\d+)", line)
        if m:
            per = [(int(a), int(w)) for a, w in re.findall(r"(\d+)\(\d+ left Q, \d+ merged, (\d+) words\)", line)]
            mine[int(m.group(1))] = (int(m.group(2)), int(m.group(3)), per)
    if not mine:
        return
    share = os.path.join(HERE, "..", "qshare")
    theirs, W = {}, None
    for line in open(os.path.join(share, "qclass-37-46.log")):
        m = re.match(r"W (\d+) ", line)
        if m:
            W = int(m.group(1)); theirs[W] = []
        m = re.match(r" +S\((\d+)\) = (\d+) words \(stay >= (\d+)\) on (\d+) rows", line)
        if m and 18 * int(m.group(1)) >= W:
            theirs[W].append((int(m.group(4)), int(m.group(2))))
    bad = [W for W in theirs if W in mine and theirs[W] != mine[W][2]]
    print(f"cases and words at the whole periods against the review thread's enumeration "
          f"({min(theirs)} to {max(theirs)} letters): compared {sum(1 for W in theirs if W in mine)}, disagreements: {bad}")
    two, bad = {}, []
    for line in open(os.path.join(share, "qhist-12-45.log")):
        m = re.match(r"W (\d+) survivors \d+ deaths (.*)", line)
        if m:
            st = sorted(int(x.split(":")[0]) for x in m.group(2).split())
            two[int(m.group(1))] = (st[-1], st[-2] if len(st) > 1 else 0)
    bad = [W for W in two if W in mine and two[W] != mine[W][:2]]
    print(f"two longest stays against the review thread's distributions ({min(two)} to {max(two)} letters): "
          f"compared {sum(1 for W in two if W in mine)}, disagreements: {bad}")
    far = [(W, mine[W][1], mine[W][0]) for W in sorted(mine) if mine[W][1] and mine[W][0] - mine[W][1] >= 37]
    print("lengths where the longest stay is at least 37 ticks above the next one (length, next, longest):", far)
    print("largest distance:", max((mine[W][0] - mine[W][1], W) for W in mine if mine[W][1]))


if __name__ == "__main__":
    main()
