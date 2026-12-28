"""Checks of Codex's lift statements (board, 27 Dec 14:16 and 14:23 UTC). y-system: y -> g_c(y), c in {A, B}, g_q(y) = scan(q, y) // 2."""
import itertools, random
T = [1494 // 6 ** j % 6 for j in range(6)]
def scan(q, y):
    o = i = 0
    while y or q: e = T[2 * q + (y & 1)]; o |= (e & 1) << i; i += 1; q = e >> 1; y >>= 1
    return o
g = lambda c, y: scan(c, y) >> 1
def path(y, cs):
    p = [y]
    for c in cs: p.append(g(c, p[-1]))
    return p
def code(p, cs): return [2 * (y & 1) + c for y, c in zip(p, cs)]
def lifts_brute(p):                     # all z-paths z_t = 2 y_t + a_t with z_(t+1) = g_b(z_t), b free
    S = [2 * p[0], 2 * p[0] + 1]
    for y in p[1:]: S = [z for z in (2 * y, 2 * y + 1) if any(g(b, w) == z for w in S for b in (0, 1))]
    return S
def lifts_factor(cd): return not any(''.join(map(str, cd)).find(f) >= 0 for f in ('31', '101', '201'))
random.seed(1); bad = 0; n = 0
for L in range(1, 13):
    for cs in itertools.product((0, 1), repeat=L) if L <= 10 else (tuple(random.randrange(2) for _ in range(L)) for _ in range(3000)):
        for y0 in (1, 2, 3, 5, 6, 11):
            p = path(y0, cs); n += 1; bad += bool(lifts_brute(p)) != lifts_factor(code(p, cs))
print(f"one lift exists iff the code avoids 31, 101, 201: {n} paths, mismatches {bad}")
# Lift as a transducer on codes: input code 2p + c, state a = extra bit; output 2a + b (the lifted code), next state a'.
TR = {}
for p, c, a, b in itertools.product((0, 1), repeat=4):
    q = T[2 * b + a] >> 1                       # state after reading a from A (b = 0) or B (b = 1)
    eff = 0 if q == 0 else 1 if q == 1 else p   # C acts as A on even y and as B on odd y
    if eff == c: TR.setdefault((2 * p + c, a), []).append((2 * a + b, p ^ (q != 0)))
def lift_codes(cd):
    out = set()
    def go(i, a, acc):
        if i == len(cd): out.add(tuple(acc)); return
        for o, a2 in TR.get((cd[i], a), []): go(i + 1, a2, acc + [o])
    for a in (0, 1): go(0, a, [])
    return out
def times(cd, k):
    if k == 0: return True
    return any(times(list(w), k - 1) for w in lift_codes(cd))
bad = 0
for cs in itertools.product((0, 1), repeat=9):
    p = path(1, cs); cd = code(p, cs)
    bad += (len(lift_codes(cd)) > 0) != bool(lifts_brute(p))
print("transducer agrees with brute force on 512 paths from 1:", bad == 0, "| transducer:", sorted(TR.items()))
print("code 3001 lifts once:", times([3, 0, 0, 1], 1), " twice:", times([3, 0, 0, 1], 2), "| its lifts:", sorted(lift_codes([3, 0, 0, 1])))
c1 = c2 = 0
for cs in itertools.product((0, 1), repeat=8):
    cd = code(path(1, cs), cs); c1 += times(cd, 1); c2 += times(cd, 2)
print("eight-tick paths from 1 that lift at least once / twice:", c1, c2)
