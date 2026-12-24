"""Independent check of the argument (board, Codex, 2026-12-24 05:51 UTC) that every orbit of G is tiled by
zeros and four-phase tiles after 20n + 1 ticks.  G is 14247's scanner started in C with no deleted cell.

Run from the repository root:  python3 -B claude/review/checks/g14247_proof_check.py      (about 1 s)

Checked here, all finite:
  (a) the scanner table used is 14247's own;
  (b) for the 16 odd five-cell starts, the low five cells of G^4 are one of 15, 5, 7, 29, 23, and the low
      five cells of G^4(x) depend only on the low five cells of x;
  (c) each of those five blocks returns the scanner to C, has no overflow, and maps 15 -> 5 -> 7 -> 29 -> 15,
      23 -> 29, so G(block + 32 y) = next block + 32 G(y); also G(2y) = 2 G(y);
  (d) ten stacked scanners have 1626 reachable state lists and overflow below 2^12;
  (e) the conclusion directly: every x below 2^13 is tiled and four-periodic by tick 20n + 1.
The induction that joins (b), (c) and (d) is read by hand on the board, not checked here.
"""
import re, sys
sys.path.insert(0, "claude/machines")
from show import dec

TAB = {'A': (('B', 1), ('C', 0)), 'B': (('C', 1), ('C', 1)), 'C': (('C', 0), ('A', 1))}
T = dec(14247, 3)
assert all(("ABC"[T[(q, b)][0]], T[(q, b)][1]) == TAB["ABC"[q]][b] for q in range(3) for b in (0, 1))

def G(x):
    q, out, i = 'C', 0, 0
    while x:
        q, o = TAB[q][x & 1]; out |= o << i; x >>= 1; i += 1
    while q != 'C':
        q, o = TAB[q][0]; out |= o << i; i += 1
    return out

G4 = lambda x: G(G(G(G(x))))
low = {r: G4(r) & 31 for r in range(1, 32, 2)}
assert set(low.values()) <= {15, 5, 7, 29, 23}
assert all(G4(x) & 31 == low[x & 31] for x in range(1, 1 << 14, 2))
NEXT = {15: 5, 5: 7, 7: 29, 29: 15, 23: 29}
for b, nb in NEXT.items():
    q, out = 'C', 0
    for i in range(5):
        q, o = TAB[q][(b >> i) & 1]; out |= o << i
    assert q == 'C' and out == nb
assert all(G(2 * y) == 2 * G(y) for y in range(1 << 12))
assert all(G(b + 32 * y) == NEXT[b] + 32 * G(y) for b in NEXT for y in range(1 << 10))
print("blocks after four ticks:", sorted(set(low.values())), "| block map", NEXT, "| separation identities hold")

def column(s, b):
    t = ''
    for q in s:
        q, b = TAB[q][b]; t += q
    return t, b
S = {'C' * 10}
while True:
    S2 = S | {column(s, b)[0] for s in S for b in (0, 1)}
    if S2 == S: break
    S = S2
def tail(s):
    x = 0
    for i in range(20):
        s, b = column(s, 0); x += b << i
    assert s == 'C' * 10
    return x
worst = max(map(tail, S))
assert len(S) == 1626 and worst == 3770 and worst < 1 << 12
print(f"ten stacked scanners: {len(S)} reachable state lists, largest overflow {worst}, below 2^12")

UNIT = re.compile(r'^(0|11110|10100|11100|10111)*$')
tiled = lambda x: any(UNIT.match(bin(x)[2:][::-1] + '0' * k) for k in range(5)) if x else True
assert all(tiled(G(y)) and G4(y) == y for y in range(1 << 15) if tiled(y))
late = 0
for x in range(1, 1 << 13):
    n = x.bit_length(); y = x; t = 0
    while not tiled(y):
        y = G(y); t += 1
        assert t <= 20 * n + 1
    late = max(late, t - n)
print(f"every x below 2^13 is tiled (hence four-periodic) by tick 20n + 1; in fact by tick n + {late}")
