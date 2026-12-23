"""Checks for the review of PR 54 (Lean proof that every orbit of machine 13814 repeats).

Run from the repository root:  python3 -B claude/review/checks/pr54_13814.py

Nothing here is a proof.  The script compares the definitions that the Lean files use,
transcribed by hand into Python, with the independent scanner in claude/machines/show.py
and with the definitions in door_13814.py (the checker for the paper argument).

Part 1  Lean's tick (SmallMachineSlow.lean: row, next, out, flush, scan, tick) against show.py.
Part 2  The worked examples in notes/13814-termination.md.
Part 3  Lean's defect count and barrier (SmallMachine13814Defect.lean, ...Barrier.lean)
        against door_13814.py, and the exceptional jump E with the barrier at wire 0.
Part 4  Every start below 2^16: first six-tick return, and the starts that reach 0 <-> 1.
Part 5  The sibling table 40338 (the same scanner started in state C): an exact formula for
        its tick in terms of 13814's tick, the closed set 1 mod 4, a defect count that never
        rises, and the periods seen below 2^14.
"""
import sys

sys.path.insert(0, "claude/machines")
sys.path.insert(0, "claude/review/checks")
from show import dec, step
import door_13814 as door

C = 13814
row = lambda q, b: C // 6 ** (2 * q + b) % 6
nxt = lambda q, b: row(q, b) // 2
out = lambda q, b: row(q, b) % 2
flush = lambda q: out(q, 0) + 2 * out(nxt(q, 0), 0)


def scan(q, x):
    bits = []
    while x:
        b = x % 2
        bits.append(out(q, b))
        q = nxt(q, b)
        x //= 2
    v = flush(q)
    for o in reversed(bits):
        v = o + 2 * v
    return v


def tick(x):
    return scan(0, x) // 2


def count(k, u):
    """Lean's count: a one toggles the counter, a zero costs the counter and sets it to 1."""
    c = 0
    while u:
        if u & 1 == 0:
            c += k
            k = 1
        else:
            k = 1 - k
        u >>= 1
    return c


def defect(i, u):
    return count(i % 2, u)


def at_cell(i, u, j):
    s = door.Q[i]
    for k in range(j):
        s = nxt(s, (u >> k) & 1)
    return s


def lean_barrier(i, u):
    j = 0
    while not ((i + j) % 2 == 1 and (u >> j) & 1 == 0):
        j += 1
    return j


def main():
    T = dec(13814, 3)
    # Part 1
    names = "ABC"
    print("table:", {names[q] + str(b): names[nxt(q, b)] + str(out(q, b)) for q in range(3) for b in range(2)})
    assert all(flush(q) == out(q, 0) + 2 * flush(nxt(q, 0)) for q in range(3))
    n1 = 1 << 16
    bad = sum(tick(x) != step(T, 3, x) for x in range(n1))
    print(f"1. Lean's tick against show.py below 2^16: {bad} mismatches")
    assert bad == 0

    # Part 2
    orbit = [3141]
    for _ in range(7):
        orbit.append(tick(orbit[-1]))
    print("2. orbit of 3141:", orbit)
    assert orbit == [3141, 682, 887, 937, 1396, 1787, 509, 682]
    p = (1, 0)
    seq = [(p, lean_barrier(*p))]
    for _ in range(2):
        p = door.tick(*p)
        seq.append((p, lean_barrier(*p)))
    print("   pairs from (1,0) with barrier heights:", seq)
    assert seq == [((1, 0), 0), ((2, 0), 1), ((3, 1), 2)]

    # Part 3
    n3 = 1 << 14
    mm_d = mm_b = e_all = e_zero = 0
    e_min = e_zero_min = 99
    for i in range(6):
        for u in range(n3):
            mm_d += defect(i, u) != door.D(i, u)
            b = lean_barrier(i, u)
            mm_b += b != door.barrier(i, u)
            if at_cell(i, u, b) == 1 and (u >> b) > 0 and (u >> (b + 1)) & 1 == 0:
                j, v = door.tick(i, u)
                drop = defect(i, u) - defect(j, v)
                e_all += 1
                e_min = min(e_min, drop)
                if b == 0:
                    e_zero += 1
                    e_zero_min = min(e_zero_min, drop)
    print(f"3. defect: {mm_d} mismatches, barrier: {mm_b} mismatches on 6 x 2^14 pairs")
    print(f"   E events: {e_all}, least drop {e_min}; with the barrier at wire 0: {e_zero}, least drop {e_zero_min}")
    assert mm_d == 0 and mm_b == 0 and e_min >= 2 and e_zero_min >= 2

    # Part 4
    exceptions = [0, 1, 6, 7, 8, 14, 15, 21, 26, 49, 54, 99, 101, 120, 126, 127, 446]
    latest = 0
    two_cycle = []
    for x in range(n1):
        o = [x]
        for _ in range(6):
            o.append(step(T, 3, o[-1]))
        t = 0
        while o[t + 6] != o[t]:
            o.append(step(T, 3, o[-1]))
            t += 1
            assert t < 1000
        latest = max(latest, t)
        if o[t] <= 1:
            two_cycle.append(x)
    print(f"4. below 2^16: latest first six-tick return at tick {latest}; starts reaching 0 <-> 1: {len(two_cycle)}")
    assert two_cycle == exceptions

    # Part 5
    T2 = dec(40338, 3)
    R = lambda x: step(T2, 3, x)
    F = lambda x: step(T, 3, x)
    TB = lambda w: F(2 * w) // 2          # 13814's scan from B with the first output dropped
    bad_formula = bad_closed = 0
    for x in range(1, n1):
        a = (x & -x).bit_length() - 1
        y = (x >> a) >> 1
        want = (1 << (a - 1)) * (1 + 4 * F(y)) if a >= 1 else 2 * F(y)
        bad_formula += R(x) != want
        if x % 4 == 1:
            w = x >> 2
            bad_closed += F(2 * w) % 2 != 1 or R(x) != 2 + 4 * TB(w) or R(R(x)) != 1 + 4 * F(TB(w))
    print(f"5. 40338 below 2^16: tick formula {bad_formula} mismatches; two-tick form on 1 mod 4: {bad_closed} mismatches")
    assert bad_formula == 0 and bad_closed == 0
    # The scan from B is Lean's G at a phase with q = 1.
    assert all(TB(w) == F(w ^ 1) for w in range(n1))
    # Every orbit reaches 0 or the set 1 mod 4 no later than its second odd value.
    most_odd = 0
    for x in range(1 << 14):
        odd = 0
        for _ in range(200):
            if x == 0 or x % 4 == 1:
                break
            odd += x % 2
            x = R(x)
        else:
            raise AssertionError("no entry")
        most_odd = max(most_odd, odd)
    print(f"   odd values seen before reaching 0 or 1 mod 4, below 2^14: at most {most_odd}")
    assert most_odd <= 1
    assert [x for x in range(1 << 14) if R(x) == x] == [0] and R(3) == 0
    d0 = lambda x: 0 if x == 0 else count(1, x) - ((x & -x).bit_length() - 1)
    rises = never = latest = 0
    periods = {}
    ticks = 200
    for x in range(n3):
        o = [x]
        for _ in range(ticks):
            o.append(R(o[-1]))
        rises += sum(d0(o[t + 1]) > d0(o[t]) for t in range(ticks))
        seen = {}
        for t, v in enumerate(o):
            if v in seen:
                periods[t - seen[v]] = periods.get(t - seen[v], 0) + 1
                latest = max(latest, seen[v])
                break
            seen[v] = t
        else:
            never += 1
    print(f"   40338 below 2^14, {ticks} ticks each: defect rises {rises} times; no repeat: {never}; "
          f"periods {dict(sorted(periods.items()))}; latest entry at tick {latest}")
    assert rises == 0 and never == 0
    print("All checks passed.")


if __name__ == "__main__":
    main()
