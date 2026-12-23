"""Machine 13814: the finite checks behind the argument that every start acquires finitely many blocks.

Remainder system (PR 52): a locked number is x = P_i + 32u, and one tick sends (i, u) to (i+1, T_i(u)), where
T_i scans u from state q_i (A if Q_i = 0, B if Q_i = 1), low cell first, and drops the first output.  A lock
removes the low five cells of u when they equal V_i (phase +2) or W_i (phase +3).

Vocabulary, for a remainder u at phase i (cells numbered from 0 at the low end):
  frozen-type cell   a cell j with i + j odd; the other cells are free-type
  barrier b          the lowest frozen-type cell that holds 0 (it may lie above the top one)
  wall / top end     the barrier is a wall if some cell above it holds 1, otherwise it is the top end
  defect count D     number of zeros whose distance to the previous zero is odd, counting a virtual zero on
                     a free-type position below cell 0; a 2-state automaton, see D()
  crystal U_i        the infinite word W_i W_{i+3} W_i W_{i+3} ...
  gap g              b minus the number of low cells that agree with U_i
  tick kinds         C  : the scanner arrives at the barrier in state C
                     Bw : it arrives in B, the barrier is a wall, and the cell above the wall holds 1
                     Bt : it arrives in B and the barrier is the top end
                     E  : it arrives in B, the barrier is a wall, and the cell above the wall holds 0

What is checked (the argument itself is in MESSAGE_BOARD.md, 2026-12-23):
  0  the 2-state defect counter is a potential for the refined rewriting rules (every rule, both states)
  1  one-tick facts, exhaustively: D never rises, V lock -1, W lock 0, E tick -2 or more; barrier -1 / +1;
     gap rule; exact update of (b, g) when g <= 1; the top end stays the top end
  2  a locked block cycles on its own; k stacked W blocks put the barrier at 5k or higher
  3  the finite system for g <= 1 (60 states for each barrier type): every cycle has net barrier change 0
  4  climbing streaks are short compared with the barrier height (see also streak_13814.py)
  5  un-parsed runs: barrier bounded, remainder 6-periodic
  6  parsed runs: V locks at most D(start), W locks between V locks at most (highest barrier)/5, locks stop
  7  long random tapes

Run from the repository root:  python3 claude/review/checks/door_13814.py [bits]     (default 14)
"""
import sys, random
sys.path.insert(0, "claude/machines")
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
    """One tick, with everything the argument talks about."""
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
    elif wall and d == 0: kind = 'E'
    elif wall: kind = 'Bw'
    else: kind = 'Bt'
    return dict(n=n, b=b, arr=arr, wall=wall, d=d, e=e, kind=kind, out=out)

def scan_states(i, length):
    """Arriving state at each cell of the crystal U_i."""
    s = 'AB'[Q[i]]; seq = []
    for j in range(length):
        seq.append(s); s = NX[(s, crystal_bit(i, j))][0]
    return seq

# ---------------------------------------------------------------------------------------------------------
# 0. The defect counter as a potential.  Refined head letters: a = A on a free-type cell, b = B on a free-type
#    cell, p = B on a frozen-type cell, c = C on a frozen-type cell ("type" is relative to the zeros already
#    passed, so it is reset when the head crosses a frozen-type zero).  Reading a word from state k in {1, 2}
#    gives (end state, weight); a head letter moves to the state its type dictates and costs 1 when the state
#    before it disagrees with its type (a defect the head is carrying).
REFINED = {('a', '0'): ('0', 'p'), ('a', '1'): ('0', 'c'), ('b', '0'): ('1', 'c'), ('b', '1'): ('1', 'p'),
           ('p', '1'): ('1', 'b'), ('c', '1'): ('1', 'a'), ('p', '0'): ('1', 'c'), ('c', '0'): ('0', 'c')}
PROJECT = {'a': 'A', 'b': 'B', 'p': 'B', 'c': 'C'}

def weigh(word, k):
    w = 0
    for ch in word:
        if ch == '0': w += (k == 2); k = 2
        elif ch == '1': k = 3 - k
        elif ch in 'ab': w += (k == 2); k = 1
        else: w += (k == 1); k = 2
    return k, w

def check_potential():
    n = 0
    for (h, x), (o, h2) in REFINED.items():                       # head rules, and they refine the scanner table
        assert NX[(PROJECT[h], int(x))] == (PROJECT[h2], int(o))
        for k in (1, 2):
            (e1, w1), (e2, w2) = weigh(h + x, k), weigh(o + h2, k); assert e1 == e2 and w1 >= w2; n += 1
    for lhs, rhs in (('a', '01'), ('b', '1'), ('p', '1'), ('c', ''), ('0', '')):   # at the end of the word
        for k in (1, 2):
            assert weigh(lhs, k)[1] >= weigh(rhs, k)[1]; n += 1
    start = lambda i: 1 if i % 2 == 0 else 2
    for i in range(6):                                            # tick rules: the low cell is read and leaves
        for x in '01':
            if i % 2 == 0: head = REFINED[('ab'[Q[i]], x)][1]
            else: head = REFINED[('p', x)][1]
            (e1, w1), (e2, w2) = weigh(x, start(i)), weigh(head, start(i + 1)); assert e1 == e2 and w1 >= w2; n += 1
        head = REFINED[('ab'[Q[i]] if i % 2 == 0 else 'p', '0')][1]             # empty remainder
        rest = {'p': '1', 'c': ''}[head]
        assert 0 >= weigh(rest, start(i + 1))[1]; n += 1
    bits5 = lambda v: ''.join(str((v >> j) & 1) for j in range(5))
    for i in range(6):                                            # lock rules
        e, w = weigh(bits5(V[i]), start(i)); assert e == start(i + 2) and w == 1; n += 1
        e, w = weigh(bits5(W[i]), start(i)); assert e == start(i + 3) and w == 0; n += 1
    for k in (1, 2):                                              # B fills a frozen-type zero and the next cell is 0
        (e1, w1), (e2, w2) = weigh('p00', k), weigh('10c', k); assert e1 == e2 and w1 == w2 + 2; n += 1
    random.seed(7)
    for _ in range(3000):                                         # the refined rules compute the tick
        i = random.randrange(6); u = random.getrandbits(random.randrange(0, 50))
        word = [str((u >> j) & 1) for j in range(u.bit_length())]
        x = word[0] if word else '0'
        head = REFINED[(('ab'[Q[i]] if i % 2 == 0 else 'p'), x)][1]; out = []
        for x in word[1:]:
            o, head = REFINED[(head, x)]; out.append(o)
        out += {'a': ['0', '1'], 'b': ['1'], 'p': ['1'], 'c': []}[head]
        assert sum(1 << j for j, ch in enumerate(out) if ch == '1') == tick(i, u)[1]
    return n

def facts(i, u, n_locks=None):
    """Assert every one-tick fact used by the argument for the remainder u at phase i.  Returns the tick kind."""
    r = look(i, u); j, u2 = tick(i, u)
    assert r['out'] == u2, "scanner model disagrees with the table"
    b, k = r['b'], r['kind']
    d0, d1 = D(i, u), D(j, u2)
    assert d1 <= d0, ("defect count rose", i, u)
    assert (d0 == 0) == (not r['wall']), ("D = 0 must mean no wall", i, u)
    b2 = barrier(j, u2); g0 = gap(i, u, b); g1 = gap(j, u2, b2)
    if not r['wall']: assert b2 >= u2.bit_length(), ("the top end must stay the top end", i, u)
    if k == 'C':
        assert b2 == b - 1 and g1 <= max(g0 - 2, 0), ("C tick", i, u)
        if g0 <= 1: assert g1 == 0
    elif k == 'E':
        assert d1 <= d0 - 2, ("E tick must remove two defects", i, u)
        assert b2 >= b + 1
        if r['e'] == 1: assert b2 >= b + 3
    else:
        assert b2 == b + 1 and g1 <= max(g0, 1), ("B tick", i, u)
        if g0 <= 1: assert g1 == (g0 ^ (1 - r['d'])), ("gap update", i, u)
    if g0 <= 1:                               # the arriving state is the crystal's, flipped when g = 1
        sc = scan_states(i, b + 1)[b]
        assert sc in 'BC' and (r['arr'] == sc) == (g0 == 0), ("arriving state", i, u)
    if u % 32 == V[i]:
        assert D((i + 2) % 6, u >> 5) == d0 - 1 and b <= 3, ("V lock", i, u)
        if n_locks is not None: n_locks['V'] += 1
    if u % 32 == W[i]:
        assert D((i + 3) % 6, u >> 5) == d0 and b >= 5, ("W lock", i, u)
        if n_locks is not None: n_locks['W'] += 1
    return k

def main(bits):
    random.seed(13814)
    n = check_potential()
    print(f"0. defect counter: {n} rule inequalities hold (head, end, tick and lock rules, both states);")
    print("   V locks cost exactly 1, W locks 0, and 'B fills a frozen-type zero, next cell 0' costs exactly 2")

    print(f"1. one-tick facts, every remainder below 2^{bits} at six phases")
    cnt = dict(C=0, E=0, Bw=0, Bt=0); n_locks = dict(V=0, W=0); checked = 0
    for i in range(6):
        for u in range(1 << bits):
            cnt[facts(i, u, n_locks)] += 1; checked += 1
    print(f"   {checked} ticks: D never rises; D = 0 exactly when there is no wall; the top end stays the top end;")
    print("   the barrier moves -1 on a C tick and +1 on a Bw or Bt tick; E ticks remove at least two defects;")
    print("   gap rule: C gives g' <= max(g-2, 0), Bw and Bt give g' <= max(g, 1), with the exact update when g <= 1")
    print(f"   tick kinds: {cnt}")
    print(f"   locks available: V {n_locks['V']} (each lowers D by exactly 1; barrier at most 3), W {n_locks['W']} (D unchanged; barrier at least 5)")

    print("2. a locked block keeps cycling and the rest evolves on its own")
    for _ in range(20000):
        i = random.randrange(6); u2 = random.getrandbits(random.randrange(0, 60))
        for row, sh in ((V, 2), (W, 3)):
            j, x = tick(i, row[i] + 32 * u2)
            assert x == row[j] + 32 * tick((i + sh) % 6, u2)[1], (i, u2)
    for i in range(6):
        for j in range(60):
            if (i + j) % 2 == 1: assert crystal_bit(i, j) == 1
    print("   40000 random checks of T_i(V_i + 32u) = V_{i+1} + 32 T_{i+2}(u) and T_i(W_i + 32u) = W_{i+1} + 32 T_{i+3}(u);")
    print("   every frozen-type cell of U_i holds 1, so k stacked W blocks put the barrier at 5k or higher")

    print("3. the finite system for gap <= 1")
    S = {i: scan_states(i, 200) for i in range(6)}
    for i in range(6): assert all(S[i][j] == S[i][j + 10] for j in range(190)), "state sequence not 10-periodic"
    flip = {'B': 'C', 'C': 'B'}
    for dval, name in ((0, "top end"), (1, "wall")):
        states = [(i, r, g) for i in range(6) for r in range(10) if (i + r) % 2 == 1 for g in (0, 1)]
        drift = set(); cyc = set(); worst = 0
        for st in states:
            seen = {}; cur = st; h = 0; t = 0; top = 0
            while cur not in seen:
                seen[cur] = (t, h); i, r, g = cur
                arr = S[i][r] if g == 0 else flip[S[i][r]]
                if arr == 'C': cur = ((i + 1) % 6, (r - 1) % 10, 0); h -= 1
                else: cur = ((i + 1) % 6, (r + 1) % 10, g ^ (1 - dval)); h += 1
                t += 1; top = max(top, h)
            t0, h0 = seen[cur]; drift.add(h - h0); cyc.add(t - t0); worst = max(worst, top)
        print(f"   {name}: {len(states)} states, cycle lengths {sorted(cyc)}, net barrier change per cycle {sorted(drift)}, largest climb before the cycle closes {worst}")
        assert drift == {0}
    n_real = 0
    for i in range(6):
        for b in range(21, 61):
            if (i + b) % 2 == 0: continue
            for g in (0, 1):
                low = sum(crystal_bit(i, j) << j for j in range(b)) ^ ((1 << (b - 1)) if g else 0)
                ii, u, bb, gg = i, low, b, g
                for t in range(40):                                # top end, followed for 40 ticks
                    r = look(ii, u); assert r['b'] == bb and gap(ii, u, bb) == gg and not r['wall']
                    arr = S[ii][bb % 10] if gg == 0 else flip[S[ii][bb % 10]]
                    assert arr == r['arr']
                    bb, gg = (bb - 1, 0) if arr == 'C' else (bb + 1, gg ^ 1)
                    ii, u = tick(ii, u); n_real += 1
                for _ in range(20):                                # wall with the cell above it holding 1, one tick
                    up = (random.getrandbits(random.randrange(0, 30)) << 1) | 1
                    u = low | (up << (b + 1)); r = look(i, u); j, u2 = tick(i, u)
                    assert r['b'] == b and r['wall'] and r['kind'] in ('C', 'Bw')
                    b2 = barrier(j, u2); g2 = gap(j, u2, b2)
                    assert (b2, g2) == ((b - 1, 0) if r['kind'] == 'C' else (b + 1, g)); n_real += 1
    print(f"   the finite system reproduces {n_real} real ticks (crystal below the barrier, both barrier types)")

    print("4. climbing streaks (consecutive Bw ticks, or consecutive Bt ticks) against the barrier height at their start")
    worst = {'Bw': -99, 'Bt': -99}; longest = {'Bw': 0, 'Bt': 0}; ticks = 0
    starts = [(i, u) for i in range(6) for u in range(1 << min(bits - 2, 12))]
    for _ in range(600): starts.append((random.randrange(6), random.getrandbits(random.randrange(20, 90))))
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
    print(f"   {len(starts)} starts, {ticks} ticks: longest streak minus barrier height at its start: wall {worst['Bw']}, top end {worst['Bt']} (the argument allows 6)")
    assert max(worst.values()) <= 6

    print("5. un-parsed runs: the barrier stays bounded and the remainder becomes 6-periodic")
    worst_b = 0; worst_t = 0; n_seeds = 0
    for i0 in range(6):
        for u0 in range(1 << min(bits, 12)):
            i, u = i0, u0; hist = []; bmax = 0; n0 = max(u0.bit_length(), 1)
            for t in range(60 * n0 + 600):
                hist.append(u); bmax = max(bmax, barrier(i, u))
                if t >= 6 and hist[t - 6] == u: break
                i, u = tick(i, u)
            else: raise AssertionError(("not periodic", i0, u0))
            n_seeds += 1; worst_b = max(worst_b, bmax - n0); worst_t = max(worst_t, t)
    print(f"   {n_seeds} remainders: all 6-periodic; largest (highest barrier - starting width) {worst_b}; longest time to the cycle {worst_t} ticks")

    print("6. parsed runs (locks taken as soon as they appear)")
    most_v = 0; most_w = 0; most_total = 0; slack = 99; n_runs = 0; last = 0
    for i0 in range(6):
        for u0 in range(1 << min(bits, 12)):
            i, u = i0, u0; d0 = D(i, u); nv = 0; total = 0
            vi, v, k, bmax = i, u, 0, 0                # un-parsed copy of the remainder at the last V lock
            span = 40 * max(u0.bit_length(), 1) + 300
            for t in range(span):
                while True:
                    if u % 32 == V[i]:
                        i, u = (i + 2) % 6, u >> 5; nv += 1; total += 1; last = max(last, t)
                        vi, v, k, bmax = i, u, 0, 0
                    elif u % 32 == W[i]:
                        i, u = (i + 3) % 6, u >> 5; k += 1; total += 1; last = max(last, t)
                        assert all(((v >> j) & 1) == crystal_bit(vi, j) for j in range(5 * k)), ("W stack", i0, u0)
                        assert barrier(vi, v) >= 5 * k, ("barrier below the W stack", i0, u0)
                    else: break
                bmax = max(bmax, barrier(vi, v)); most_w = max(most_w, k); slack = min(slack, bmax - 5 * k)
                i, u = tick(i, u); vi, v = tick(vi, v)
            assert nv <= d0, ("more V locks than defects", i0, u0)
            most_v = max(most_v, nv); most_total = max(most_total, total); n_runs += 1
    print(f"   {n_runs} runs: V locks never exceed D(start) (most {most_v}); every W stack is crystal with the barrier above it;")
    print(f"   most W locks between V locks {most_w}, most locks on one run {most_total}, last lock at tick {last}")

    print("7. long random tapes")
    worst_ratio = 0.0; worst_b = 0; n_t = 0; most_e = 0; long_ticks = 0
    for _ in range(40):
        i = random.randrange(6); n0 = random.randrange(100, 161); u = random.getrandbits(n0) | (1 << (n0 - 1))
        d0 = D(i, u); e_ticks = 0; hist = []; bmax = 0
        for t in range(60 * n0 + 2000):
            hist.append(u)
            if t >= 6 and hist[t - 6] == u: break
            k = facts(i, u); e_ticks += (k == 'E'); bmax = max(bmax, barrier(i, u)); long_ticks += 1
            i, u = tick(i, u)
        else: raise AssertionError("not periodic")
        assert 2 * e_ticks <= d0
        n_t += 1; worst_ratio = max(worst_ratio, t / n0); worst_b = max(worst_b, bmax - n0); most_e = max(most_e, e_ticks)
    print(f"   {n_t} tapes of 100 to 160 cells, {long_ticks} ticks, every one-tick fact re-checked on each: all 6-periodic; E ticks at most D(start)/2 (most {most_e}); longest time to the cycle {worst_ratio:.2f} ticks per cell; highest barrier minus starting width {worst_b}")
    fam_ticks = 0; fam_ratio = 0.0; fam_streak = 0
    for m in (16, 32, 64, 128):                       # the slow family of PR 53: remainder 9 * 2^m
        for i0 in range(6):
            i, u = i0, 9 << m; hist = []; streak = 0
            for t in range(60 * (m + 4) + 2000):
                hist.append(u)
                if t >= 6 and hist[t - 6] == u: break
                k = facts(i, u); streak = streak + 1 if k in ('Bw', 'Bt') else 0; fam_streak = max(fam_streak, streak)
                i, u = tick(i, u); fam_ticks += 1
            else: raise AssertionError("not periodic")
            fam_ratio = max(fam_ratio, t / (m + 4))
    print(f"   remainders 9 * 2^m for m = 16, 32, 64, 128 at six phases, {fam_ticks} ticks, every one-tick fact re-checked: all 6-periodic; longest time to the cycle {fam_ratio:.2f} ticks per cell; longest climbing streak {fam_streak}")
    print("all checks passed")

if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 14)
