"""Independent replay of the 315 cycle classification (PR 23, board 2026-12-20 23:02 UTC).

Everything is rebuilt from the scanner table in claude/machines/show.py; nothing is
imported from experiments/SmallMachine315Evidence.py.

  1. the base-4 recurrence, the trailing-zero lemma and digit deletion, below 2^18
  2. the residue graph mod 2^k for k = 3..12: longest path counted in visits to nonzero
     multiples of four (strongly connected components, then longest path)
  3. every x < 2^20 followed to its cycle
  4. Codex's two repeated-block identities (22:42 and 22:43 UTC) with their D and H scores

Run:  python3 -B claude/review/checks/cycles_315.py      (about one minute)
"""
import os
import sys
import time

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "machines"))
from show import dec, step

T = dec(315, 3)
TAB = {}
for q in range(3):
    for v in range(256):
        s, o = q, 0
        for i in range(8):
            s, b = T[s, (v >> i) & 1]
            o |= b << i
        TAB[q, v] = (s, o)


def F(x):
    """One tick of 315: scan low bit first from state 0, flush to the quiet state 1, drop the first bit."""
    q, out, i = 0, 0, 0
    while x >> i:
        q, o = TAB[q, (x >> i) & 255]
        out |= o << i
        i += 8
    while q != 1:
        q, b = T[q, 0]
        out |= b << i
        i += 1
    return out >> 1


def v2(x):
    return (x & -x).bit_length() - 1


def rec(x):
    if x == 0:
        return 0
    u, d = divmod(x, 4)
    if d == 0:
        return 2 * F(2 * u)
    return 4 * F(u) + 2 * (1 - u % 2) + (d == 2)


def marked_bound(k):
    """Longest path in the residue graph mod 2^k, counted in visits to nonzero multiples of four.
    Returns None when some cycle of the graph passes through such a residue."""
    M = 1 << k
    E = [(F(r) % M, F(r + M) % M) for r in range(M)]
    mark = [int(r != 0 and r % 4 == 0) for r in range(M)]
    index = [None] * M
    low = [0] * M
    on = [False] * M
    comp = [None] * M
    st, idx, nc = [], 0, 0
    for root in range(M):
        if index[root] is not None:
            continue
        work = [(root, 0)]
        while work:
            v, i = work.pop()
            if i == 0:
                index[v] = low[v] = idx
                idx += 1
                st.append(v)
                on[v] = True
            descended = False
            for j in range(i, 2):
                w = E[v][j]
                if index[w] is None:
                    work.append((v, j + 1))
                    work.append((w, 0))
                    descended = True
                    break
                if on[w]:
                    low[v] = min(low[v], index[w])
            if descended:
                continue
            if low[v] == index[v]:
                while True:
                    w = st.pop()
                    on[w] = False
                    comp[w] = nc
                    if w == v:
                        break
                nc += 1
            if work:
                p = work[-1][0]
                low[p] = min(low[p], low[v])
    size, cm = [0] * nc, [0] * nc
    for r in range(M):
        size[comp[r]] += 1
        cm[comp[r]] += mark[r]
    cyc = [False] * nc
    for r in range(M):
        if size[comp[r]] > 1 or r in E[r]:
            cyc[comp[r]] = True
    if any(cyc[c] and cm[c] for c in range(nc)):
        return None
    # Tarjan numbers components in reverse topological order: successors get smaller ids.
    best = [0] * nc
    members = [[] for _ in range(nc)]
    for r in range(M):
        members[comp[r]].append(r)
    for c in range(nc):
        b = 0
        for r in members[c]:
            for w in E[r]:
                if comp[w] != c:
                    b = max(b, best[comp[w]])
        best[c] = b + cm[c]
    return max(best)


def b4(x):
    s = ""
    while x:
        s = "0123"[x & 3] + s
        x >>= 2
    return s


def D(x):
    if x == 0:
        return 0
    s = b4(x)
    return (s[0] not in "23") + sum(s[i:i + 2] not in ("21", "12", "32") for i in range(len(s) - 1))


def H(x):
    s = b4(x)
    m = len(s)
    return min(sum(c != d for c, d in zip(s, t)) for t in (("21" * m)[:m], ("3" + "21" * m)[:m]))


def Z(x):
    return max(len(r) for r in bin(x)[2:].split("1"))


def main():
    t0 = time.time()
    assert all(F(x) == step(T, 3, x) for x in range(1 << 13))
    assert all(rec(x) == F(x) for x in range(1 << 18))
    assert all(v2(F(x)) == v2(x) - 1 for x in range(2, 1 << 18, 2))
    assert all(F(x) >> 2 == F(x >> 2) for x in range(1 << 18) if x % 4)
    print("below 2^18: recurrence, v2(F x) = v2(x) - 1 on positive even x, and digit deletion off multiples of 4 all hold")

    for k in range(3, 13):
        b = marked_bound(k)
        print("  residues mod 2^%-2d: %s" % (k, "a cycle passes through a nonzero multiple of 4" if b is None
                                             else "at most %d visits to nonzero multiples of 4" % b))

    ok = all(F(3 * 4**m // 5) == 9 * 4**m // 10 and F(9 * 4**m // 10) == 3 * 4**m // 5
             and b4(3 * 4**m // 5) == ("21" * m)[:m] and b4(9 * 4**m // 10) == ("3" + "21" * m)[:m] for m in range(1, 200))
    print("two-cycle floor(3*4^m/5) <-> floor(9*4^m/10) at base-4 lengths 1..199:", ok)

    N = 1 << 20
    cyc_of, pre, maxw, cycles = {}, {}, {}, {}
    for x in range(N):
        if x in cyc_of:
            continue
        path, pos, y = [], {}, x
        while y not in cyc_of and y not in pos:
            pos[y] = len(path)
            path.append(y)
            y = F(y)
        if y in pos:
            c = path[pos[y]:]
            cycles[min(c)] = c
            for v in c:
                cyc_of[v], pre[v], maxw[v] = min(c), 0, max(z.bit_length() for z in c)
            path = path[:pos[y]]
        for v in reversed(path):
            n = F(v)
            cyc_of[v], pre[v], maxw[v] = cyc_of[n], pre[n] + 1, max(v.bit_length(), maxw[n])
    pred = {0: [0]}
    for m in range(1, 40):
        a, b = 3 * 4**m // 5, 9 * 4**m // 10
        pred[min(a, b)] = sorted([a, b])
    print("all x < 2^20: %d cycles reached, all on the predicted list: %s, predicted cycles below 2^20 not reached: %s"
          % (len(cycles), all(sorted(c) == pred.get(m) for m, c in cycles.items()), [m for m in pred if m < N and m not in cycles]))
    by = {}
    for x in range(1, N):
        w = x.bit_length()
        r = by.setdefault(w, [0, 0, x])
        if pre[x] > r[0]:
            r[0], r[2] = pre[x], x
        r[1] = max(r[1], maxw[x] - w)
    print("  width: longest wait before the cycle (start), largest width gain")
    for w in (8, 12, 16, 20):
        print("  %5d: %4d (%d), %d" % (w, by[w][0], by[w][2], by[w][1]))

    ok1 = ok2 = True
    for n in range(2, 60):
        c = [int("20" * n, 4)]
        for _ in range(3):
            c.append(F(c[-1]))
        want = [int(s, 4) for s in ("20" * n, "30" * n, "10" + "30" * (n - 1) + "2", "1" + "30" * (n - 1) + "23")]
        ok1 &= c == want and D(c[2]) == D(c[3]) == 2 * n + 1 and H(c[2]) == H(c[3]) == 2 * n and max(Z(c[2]), Z(c[3])) <= 2
        c = [int("120" * n, 4)]
        for _ in range(4):
            c.append(F(c[-1]))
        want = [int(s, 4) for s in ("120" * n, "210" * n, "312" * n, "201" * n, "302" + "102" * (n - 1))]
        ok2 &= (c == want and [D(v) for v in c[2:]] == [H(v) for v in c[2:]] == [2 * n - 1, 2 * n, 2 * n]
                and [Z(v) for v in c[2:]] == [1, 4, 2] and all(v.bit_length() == 6 * n for v in c[2:]))
    print("Codex 22:42 family (20)^n, n = 2..59, words, D = 2n+1, H = 2n, zero runs <= 2:", ok1)
    print("Codex 22:43 family (120)^n, n = 2..59, words, D = H = 2n-1, 2n, 2n, zero runs 1, 4, 2:", ok2)
    print("done in %.0fs" % (time.time() - t0))


if __name__ == "__main__":
    main()
