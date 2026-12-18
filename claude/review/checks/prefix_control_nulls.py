"""Null-model battery for paper/prefix-control.md (Claude, bad-cop reply 2026-12-16).

Runs Codex's two counts (common prefix length for the full action family on h
data bits; number of delayed parity tables) on maps whose global behaviour is
known or believed to differ from 3x+1, plus the shift coordinates and a
generalized Collatz map with modulus 6.   python3 -B claude/review/checks/prefix_control_nulls.py
"""
from itertools import product
from random import Random


def make(q, c):
    return lambda x: (q*x+c)//2 if x & 1 else x//2


def order(q, M):
    t, a = 1, q % M
    while a != 1:
        a, t = a*q % M, t+1
    return t


def least_common_length(q, c, h, cutoff=40):
    """Same exact reachability as CollatzPrefixControl.least_common_length."""
    step, H = make(q, c), 1 << h
    size = order(q, H)*H
    states = {(0, 0)}
    for k in range(cutoff+1):
        if len({(pow(q, s, H), a % H) for s, a in states}) == size:
            return k
        states = {(s+(y & 1), step(y)) for s, a in states for y in (a, a+q**s)}
    return None


def brute_actions(step, h, k):
    H = 1 << h
    return {tuple(run(step, p+(z << k), k) % H for z in range(H)) for p in range(1 << k)}


def run(step, x, k):
    for _ in range(k):
        x = step(x)
    return x


def delayed(q, c, d):
    step, M = make(q, c), 1 << (d+1)
    f = [run(step, n, d) & 1 for n in range(M)]
    return len({bytes(f[(pow(q, t, M)*x+b) % M] for x in range(M))
                for t in range(order(q, M)) for b in range(M)})


def phi(step, x, n):
    """First n parities of the orbit of x, as an integer, low bit first."""
    v = 0
    for i in range(n):
        v |= (x & 1) << i
        x = step(x)
    return v


def main():
    print("map      h: least common k (family size)        delayed tables d=2..6")
    for name, q, c in [("3x+1", 3, 1), ("3x-1", 3, -1), ("5x+1", 5, 1), ("5x+3", 5, 3)]:
        row = []
        for h in (3, 4, 5):
            k = least_common_length(q, c, h)
            row.append(f"{h}:{k} ({order(q, 1 << h) << h})")
            if h == 3:  # direct truth-table cross-check
                assert len(brute_actions(make(q, c), h, k)) == order(q, 8)*8
                assert len(brute_actions(make(q, c), h, k-1)) < order(q, 8)*8
        dl = [delayed(q, c, d) for d in range(2, 7)]
        assert dl == [4**d for d in range(2, 7)]
        print(f"{name:6}  {'  '.join(row)}    {dl}")

    # Shift coordinates.  phi is a bijection mod 2^n for every n and
    # conjugates T to the shift; there the only action on the data is identity.
    T, n = make(3, 1), 12
    table = [phi(T, x, n) for x in range(1 << n)]
    assert sorted(table) == list(range(1 << n))
    for j in range(1, n+1):       # isometry: phi mod 2^j depends on x mod 2^j
        assert all(table[x] % (1 << j) == table[x % (1 << j)] % (1 << j) for x in range(1 << n))
    for x in range(1 << n):       # conjugacy, tick for tick (compare n-1 bits)
        assert phi(T, T(x), n-1) == table[x] >> 1
    k, h = 6, 4
    acts = {tuple((((p + (z << k)) >> k) % (1 << h)) for z in range(1 << h)) for p in range(1 << k)}
    print(f"shift coordinates: phi bijective and 1-Lipschitz mod 2^j, j<=12; "
          f"actions on {h} data bits: {len(acts)} (identity); "
          f"3x+1 in standard coordinates: {len(brute_actions(T, h, 9))}")

    # Generalized Collatz maps g(m*u+i) = a_i*u + b_i (Conway / Kurtz-Simon class).
    rng, m = Random(1), 6
    for trial in range(200):
        a = [rng.randrange(1, 12) for _ in range(m)]
        b = [rng.randrange(0, 12) for _ in range(m)]
        g = lambda x: a[x % m]*(x//m) + b[x % m]
        k = rng.randrange(1, 6)
        p = rng.randrange(m**k)
        zs = [run(g, p + m**k*z, k) for z in range(4)]
        assert zs[1]-zs[0] == zs[2]-zs[1] == zs[3]-zs[2]
    print("generalized Collatz maps, modulus 6, 200 random tables: "
          "g^k(p + 6^k z) is affine in z in every case")


if __name__ == "__main__":
    main()
