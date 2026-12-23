"""Machine 13814: finite checks behind the argument that every start acquires finitely many blocks.

Remainder system (Codex, PR 52): x = P_i + 32u, one tick sends (i, u) to (i+1, T_i(u)), where T_i scans u from
state q_i (A if Q_i = 0, B if Q_i = 1), low cell first, and drops the first output.  A lock removes the low five
cells when they equal V_i (phase +2) or W_i (phase +3).

Vocabulary used below, for a remainder u at phase i (cells numbered from 0 at the low end):
  frozen-type cell   j with i + j odd; the other cells are free-type
  barrier b          the lowest frozen-type cell that holds 0 (it may lie above the top one)
  wall / top end     the barrier is a wall if some cell above it holds 1, otherwise it is the top end
  defect count D     number of zeros whose distance to the previous zero is odd, with a virtual zero on a
                     free-type position below cell 0  (a 2-state automaton, defined in D())
  crystal U_i        the infinite word W_i W_{i+3} W_i W_{i+3} ...
  gap g              b minus the number of low cells that agree with U_i

Run:  python3 door.py [bits]      (default 14; every remainder below 2^bits at all six phases)
"""
import sys, random
sys.path.insert(0, __file__.rsplit("/", 1)[0] + "/../../../machines")
sys.path.insert(0, "/home/user/numlogic/claude/machines")
from show import dec, step

T = dec(13814, 3)
P = (29, 10, 23, 9, 20, 27); V = (23, 9, 21, 26, 29, 11); W = (15, 21, 27, 29, 11, 23); Q = (0, 1, 0, 1, 1, 1)
NX = {('A', 0): ('B', 0), ('A', 1): ('C', 0), ('B', 0): ('C', 1), ('B', 1): ('B', 1), ('C', 0): ('C', 0), ('C', 1): ('A', 1)}

def F(x): return step(T, 3, x)
def tick(i, u): return (i + 1) % 6, F(u ^ Q[i])

def D(i, u):
    """Defect count.  State 1: a zero in this cell is not a defect.  State 2: it is."""
    s = 1 if i % 2 == 0 else 2; d = 0
    for j in range(u.bit_length()):
        if (u >> j) & 1: s = 3 - s
        else:
            d += (s == 2); s = 2
    return d

def crystal_bit(i, j): return (W[(i + 3 * (j // 5)) % 6] >> (j % 5)) & 1

def barrier(i, u):
    b = 0 if i % 2 else 1
    while (u >> b) & 1: b += 2
    return b

def gap(i, u, b):
    c = 0
    while c < b and ((u >> c) & 1) == crystal_bit(i, c): c += 1
    return b - c

def look(i, u):
    """One tick with everything the argument talks about."""
    n = u.bit_length(); b = barrier(i, u)
    s = 'AB'[Q[i]]; out = 0; arr = None
    for j in range(max(n, b) + 3):
        if j == b: arr = s
        s, o = NX[(s, (u >> j) & 1)]
        if j and o: out |= 1 << (j - 1)
    assert s == 'C'
    wall = b < n
    d, e = (u >> (b + 1)) & 1, (u >> (b + 2)) & 1
    if arr == 'C': kind = 'C'
    elif wall and d == 0: kind = 'E'                 # B fills a wall and the next cell is 0
    elif wall: kind = 'Bw'                           # B fills a wall, next cell is 1
    else: kind = 'Bt'                                # B arrives at the top end
    return dict(n=n, b=b, arr=arr, wall=wall, d=d, e=e, kind=kind, out=out)

def scan_states(i, length):
    """Arriving state at each cell of the crystal U_i."""
    s = 'AB'[Q[i]]; seq = []
    for j in range(length):
        seq.append(s); s = NX[(s, crystal_bit(i, j))][0]
    return seq

def main(bits):
    random.seed(13814)
    print(f"1. one-tick facts, every remainder below 2^{bits} at six phases")
    cnt = dict(C=0, E=0, Bw=0, Bt=0); n_locks = dict(V=0, W=0); checked = 0
    for i in range(6):
        for u in range(1 << bits):
            r = look(i, u); j, u2 = tick(i, u)
            assert r['out'] == u2, "scanner model disagrees with the table"
            b, k = r['b'], r['kind']; cnt[k] += 1; checked += 1
            d0, d1 = D(i, u), D(j, u2)
            assert d1 <= d0, ("defect count rose", i, u)
            assert (d0 == 0) == (not r['wall']), ("D = 0 must mean no wall", i, u)
            b2 = barrier(j, u2); g0 = gap(i, u, b); g1 = gap(j, u2, b2)
            if k == 'C':
                assert b2 == b - 1 and g1 <= max(g0 - 2, 0), ("C tick", i, u)
            elif k == 'E':
                assert d1 <= d0 - 2, ("E tick must remove two defects", i, u)
                assert b2 >= b + 1
                if r['e'] == 1: assert b2 >= b + 3
            else:
                assert b2 == b + 1 and g1 <= max(g0, 1), ("B tick", i, u)
                if g0 <= 1: assert g1 == (g0 ^ (1 - r['d'])), ("gap update", i, u)
            if g0 <= 1 and k == 'C': assert g1 == 0
            # arriving state at the barrier in the gap <= 1 regime is the crystal's, flipped when g = 1
            if g0 <= 1 and b >= 1:
                sc = scan_states(i, b + 1)[b]
                assert sc in 'BC' and (r['arr'] == sc) == (g0 == 0), ("arriving state", i, u)
            if u % 32 == V[i] and u >= 32 or (u % 32 == V[i] and bits <= 5):
                assert D((i + 2) % 6, u >> 5) == d0 - 1, ("V lock", i, u); n_locks['V'] += 1
                assert b <= 3
            if u % 32 == W[i]:
                assert D((i + 3) % 6, u >> 5) == d0, ("W lock", i, u); n_locks['W'] += 1
                assert b >= 5
    print(f"   {checked} ticks: defect count never rises; D = 0 exactly when there is no wall;")
    print(f"   barrier moves -1 on a C tick and +1 on a B tick; E ticks remove at least two defects;")
    print(f"   gap rule holds (C: g' <= max(g-2,0); B: g' <= max(g,1); exact update when g <= 1).")
    print(f"   tick kinds: {cnt}")
    print(f"   locks available: V {n_locks['V']} (each lowers D by exactly 1, barrier at most 3), W {n_locks['W']} (D unchanged, barrier at least 5)")

    print("2. a locked block keeps cycling and the rest evolves on its own")
    for _ in range(20000):
        i = random.randrange(6); u2 = random.getrandbits(random.randrange(0, 60))
        for row, sh in ((V, 2), (W, 3)):
            j, x = tick(i, row[i] + 32 * u2)
            assert x == row[j] + 32 * tick((i + sh) % 6, u2)[1], (i, u2)
    print("   40000 random checks: T_i(V_i + 32u) = V_{i+1} + 32 T_{i+2}(u) and T_i(W_i + 32u) = W_{i+1} + 32 T_{i+3}(u)")
    for i in range(6):
        for m in range(12):
            for jj in range(5):
                j = 5 * m + jj
                if (i + j) % 2 == 1: assert crystal_bit(i, j) == 1
    print("   every frozen-type cell of the crystal U_i holds 1, so k stacked W blocks put the barrier at 5k or higher")

    print("3. the finite system for gap <= 1")
    S = {i: scan_states(i, 200) for i in range(6)}
    for i in range(6): assert all(S[i][j] == S[i][j + 10] for j in range(190)), "state sequence not 10-periodic"
    for dval, name in ((0, "top end"), (1, "wall, cell above the wall is 1")):
        states = [(i, r, g) for i in range(6) for r in range(10) if (i + r) % 2 == 1 for g in (0, 1)]
        drift = set(); cyc = set(); worst = 0
        for st in states:
            seen = {}; cur = st; h = 0; t = 0; top = 0
            while cur not in seen:
                seen[cur] = (t, h); i, r, g = cur
                arr = S[i][r]; arr = arr if g == 0 else ('C' if arr == 'B' else 'B')
                if arr == 'C': cur = ((i + 1) % 6, (r - 1) % 10, 0); h -= 1
                else: cur = ((i + 1) % 6, (r + 1) % 10, g ^ (1 - dval)); h += 1
                t += 1; top = max(top, h)
            t0, h0 = seen[cur]; drift.add(h - h0); cyc.add(t - t0); worst = max(worst, top)
        print(f"   {name}: {len(states)} states, cycle lengths {sorted(cyc)}, net barrier change per cycle {sorted(drift)}, largest climb before the cycle closes {worst}")
        assert drift == {0}
    # the finite system against real tapes (top end, many ticks; wall, one tick)
    n_real = 0
    for i in range(6):
        for b in range(21, 61):
            if (i + b) % 2 == 0: continue
            for g in (0, 1):
                low = sum(crystal_bit(i, j) << j for j in range(b)) ^ ((1 << (b - 1)) if g else 0)
                ii, u, bb, gg = i, low, b, g
                for t in range(40):
                    r = look(ii, u); assert r['b'] == bb and gap(ii, u, bb) == gg and not r['wall']
                    arr = S[ii][bb % 10]; arr = arr if gg == 0 else ('C' if arr == 'B' else 'B')
                    assert arr == r['arr']
                    bb, gg = (bb - 1, 0) if arr == 'C' else (bb + 1, gg ^ 1)
                    ii, u = tick(ii, u); n_real += 1
                for _ in range(20):
                    up = (random.getrandbits(random.randrange(0, 30)) << 1) | 1       # cell b+1 holds 1
                    u = low | (up << (b + 1)); r = look(i, u); j, u2 = tick(i, u)
                    assert r['b'] == b and r['wall'] and r['kind'] in ('C', 'Bw')
                    b2 = barrier(j, u2); g2 = gap(j, u2, b2)
                    assert (b2, g2) == ((b - 1, 0) if r['kind'] == 'C' else (b + 1, g)); n_real += 1
    print(f"   the finite system reproduces {n_real} real ticks (crystal below the barrier, both barrier types)")

    print("4. climbing streaks (consecutive B ticks of one kind) against the barrier height at their start")
    worst = {'Bw': -99, 'Bt': -99}; longest = {'Bw': 0, 'Bt': 0}; ticks = 0
    starts = [(i, u) for i in range(6) for u in range(1 << min(bits - 2, 12))]
    for _ in range(600):
        starts.append((random.randrange(6), random.getrandbits(random.randrange(20, 90))))
    for _ in range(300):                             # long all-ones stretches, the best case for streaks
        k = random.randrange(10, 80); starts.append((random.randrange(6), ((1 << k) - 1) | (random.getrandbits(12) << (k + 1))))
    for i, u in starts:
        kind0 = None; length = 0; b0 = 0
        for t in range(6 * u.bit_length() + 80):
            r = look(i, u); k = r['kind']; ticks += 1
            if k in ('Bw', 'Bt') and k == kind0: length += 1
            elif k in ('Bw', 'Bt'): kind0, length, b0 = k, 1, r['b']
            else: kind0 = None
            if kind0:
                worst[kind0] = max(worst[kind0], length - b0); longest[kind0] = max(longest[kind0], length)
            i, u = tick(i, u)
    print(f"   {len(starts)} starts, {ticks} ticks: longest streak minus barrier height at its start: wall {worst['Bw']}, top end {worst['Bt']} (argument gives at most 6); longest streaks {longest}")
    assert max(worst.values()) <= 6

    print("5. end to end: the barrier stays bounded and the remainder becomes 6-periodic")
    worst_b = 0; worst_t = 0; n_seeds = 0; worst_ratio = 0.0
    for i0 in range(6):
        for u0 in range(1 << min(bits, 12)):
            i, u = i0, u0; hist = []; bmax = 0; n0 = max(u0.bit_length(), 1)
            for t in range(60 * n0 + 600):
                hist.append(u); bmax = max(bmax, barrier(i, u))
                if t >= 6 and hist[t - 6] == u: break
                i, u = tick(i, u)
            else: raise AssertionError(("not periodic", i0, u0))
            n_seeds += 1; worst_b = max(worst_b, bmax - n0); worst_t = max(worst_t, t); worst_ratio = max(worst_ratio, t / n0)
    print(f"   {n_seeds} remainders: all 6-periodic; largest (highest barrier - starting width) {worst_b}; longest time to the cycle {worst_t} ticks")
    print("all checks passed")

if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 14)
