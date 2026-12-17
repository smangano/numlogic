"""Two checks on Codex's 19:54 marker-code comparison (board, 2026-12-17).

Words are low-first bit strings ending in 1 (canonical numerals).
M = 1 0^d 1,  V_k = (10)^k 010.  For parameters (d, m, r, c) with 1 <= r < m:
  A(x)   : the last occurrence of M in x (overlaps allowed) is immediately followed by V_r
  R(x,y) : A(x) and ( not A(y)
            or  the last M of y is immediately followed by V_k for some k >= 1,
                top run of x == c + m*k, and top run of y in c + (m-r) + <m, m+1> ).

Part 1: exhaustive test, on all words up to a given length, that R has no
        composable pair of internal edges missing its shortcut (transitivity)
        and no cycle.  This tests the relation, not the reader.
Part 2: a heuristic.  For random long words ending in 0 1^t with t = 2Q, how
        often does SOME parameter choice within a rough state budget Q put the
        word in the source class of an internal edge (A(x) and top run == c+m*r)?
        The cost model d + 2r + c + 3m + 8 is mine, not Codex's count.

Imports nothing from the repository.
"""
import random, sys


def last_marker_end(x, d):
    i = x.rfind("1" + "0" * d + "1")
    return -1 if i < 0 else i + d + 2


def code_after(x, pos):
    """k >= 1 if x[pos:] starts with (10)^k 010, else 0."""
    k = 0
    while x.startswith("10", pos + 2 * k):
        if x.startswith("010", pos + 2 * k + 2):
            # prefix-free: (10)^(k+1) 010 is the code V_(k+1) only if the 10s stop here
            return k + 1
        k += 1
    return 0


def top_run(x):
    return len(x) - len(x.rstrip("1"))


def representable(v, m):
    if v < 0:
        return False
    return any((v - b * (m + 1)) % m == 0 for b in range(v // (m + 1) + 1))


def make(d, m, r, c):
    def info(x):
        e = last_marker_end(x, d)
        return 0 if e < 0 else code_after(x, e)

    def rel(x, y, kx=None, ky=None):
        kx = info(x) if kx is None else kx
        ky = info(y) if ky is None else ky
        if kx != r:
            return False
        if ky != r and ky == 0:
            return True                      # A -> outside A, no code at all
        if ky != r:
            # y outside A but carrying another code: branch (i) accepts anyway
            return True
        return top_run(x) == c + m * ky and representable(top_run(y) - c - (m - r), m)
    return info, rel


def part1(d, m, r, c, maxlen):
    info, rel = make(d, m, r, c)
    inA = []
    for n in range(1, maxlen + 1):
        for v in range(1 << (n - 1)):
            x = format(v, "0%db" % (n - 1)) + "1" if n > 1 else "1"
            if info(x) == r:
                inA.append(x)
    edges = {x: [y for y in inA if rel(x, y, r, r)] for x in inA}
    internal = sum(len(v) for v in edges.values())
    bad = 0
    for x in inA:
        for y in edges[x]:
            if y == x:
                bad += 1
            for z in edges[y]:
                bad += 1                     # any composable internal pair would need checking
    print("d=%d m=%d r=%d c=%d, words up to %d bits: |A|=%d, internal edges=%d, "
          "composable internal pairs or loops=%d" % (d, m, r, c, maxlen, len(inA), internal, bad))


def part2(Q, trials, rng, body=6000):
    t = 2 * Q
    hit = 0
    for _ in range(trials):
        x = "".join(rng.choice("01") for _ in range(body)) + "0" + "1" * t
        ok = False
        for d in range(3, Q):
            e = last_marker_end(x, d)
            if e < 0:
                continue
            r = code_after(x, e)
            if r == 0:
                continue
            for m in range(r + 1, t // r + 1):
                c = t - m * r
                if d + 2 * r + c + 3 * m + 8 <= Q:
                    ok = True
                    break
            if ok:
                break
        hit += ok
    print("Q=%4d, top run %4d: %5.1f%% of %d random words are sources of an internal edge "
          "for some parameters within budget" % (Q, t, 100.0 * hit / trials, trials))


if __name__ == "__main__":
    part1(3, 2, 1, 0, 20)
    part1(3, 2, 1, 1, 20)
    part1(4, 3, 2, 1, 22)
    rng = random.Random(20261217)
    for Q in (40, 80, 160, 320, 640):
        part2(Q, 400, rng)
