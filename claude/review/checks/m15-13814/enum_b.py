"""Bad-cop check for the M15 design (PR 114): is stage B decided by blind enumeration?

Candidate readers, none named after the proof:  b(i, u) = least cell j with  (a*i + j) mod m == r  and  bit j of u == beta,
cells above the top of u counting as zeros (beta = 0 always has an answer; for beta = 1 the reader is undefined when no cell
qualifies and the candidate is rejected).  a in {0, 1} (uses the phase or not), m in 1..6, r < m: 84 tuples before skipping the two duplicates at a=1, m=1.
Tests, exhaustive on all pairs (i, u), u < 2^BITS:
  T1  one tick with the cut fixed moves b by exactly +1 or -1 whenever the defect count is unchanged;
  T2  inserting the W block of the right phase under u raises b by at least 1 (reported: the least rise);
  T0  (control) the same with the weaker demand |change| <= 1 on every tick.
The tests use tick, D and W from door_13814.py. Only the final comparison calls the reference barrier.
Run from the repository root:  python3 claude/review/checks/m15-13814/enum_b.py [BITS]
"""
import sys, time
sys.path[:0] = ["claude/review/checks", "claude/machines"]
from door_13814 import tick, D, W, barrier
BITS = int(sys.argv[1]) if len(sys.argv) > 1 else 12
def reader(a, m, r, beta):
    def b(i, u):
        top = u.bit_length()
        for j in range(top + 2 * m + 2):
            if (a * i + j) % m == r and ((u >> j) & 1) == beta: return j
        return None
    return b
t0 = time.time(); rows = []; tested = 0
for a in (0, 1):
    for m in range(1, 7):
        for r in range(m):
            for beta in (0, 1):
                if a == 1 and m == 1: continue
                tested += 1
                b = reader(a, m, r, beta); ok1 = ok0 = True; rise = 10**9; defined = True
                for i in range(6):
                    for u in range(1 << BITS):
                        x = b(i, u)
                        if x is None: defined = False; break
                        j, v = tick(i, u); y = b(j, v)
                        if y is None: defined = False; break
                        d = y - x
                        if abs(d) > 1: ok0 = False
                        if D(j, v) == D(i, u) and abs(d) != 1: ok1 = False
                        k = (i - 3) % 6; z = b(k, W[k] + 32 * u)
                        rise = min(rise, (z if z is not None else -10**9) - x)
                    if not defined: break
                if defined: rows.append((a, m, r, beta, ok1, ok0, rise))
print(f"candidates with a defined value everywhere: {len(rows)} of {tested}; {time.time()-t0:.1f} s, all (i, u) with u < 2^{BITS}")
for a, m, r, beta, ok1, ok0, rise in rows:
    if ok1 or rise >= 1: print(f"  a={a} m={m} r={r} bit={beta}: unit move when the count is unchanged {ok1}; |change|<=1 always {ok0}; least rise under W {rise}")
same = all(reader(1, 2, 1, 0)(i, u) == barrier(i, u) for i in range(6) for u in range(1 << BITS))
print("candidate (a=1, m=2, r=1, bit=0) equals the reference barrier on every pair:", same)
