"""Bad-cop check for the revised M15 criterion (PR 114, e1f1d0b): can a useless measurement earn "composition" credit?

Step 2 of the brief credits a lemma about a state measurement m (computed from phase and remainder, not a recoding of width or
of the counter) when a second program derives from it that every infinite chain of uncharged removals forces m to be unbounded
on one fixed orbit.  With persistence, that derivation needs only:  restoring a W block raises m by a fixed positive amount.
For each measurement below, exhaustively over all pairs (i, u), u < 2^BITS:
  gain   least rise of m when the W block of the right phase is restored under u     (>= 1 is all that step 2 needs)
  tick   largest |change| of m on one fixed-cut tick, at BITS-4 and at BITS          (bounded or growing with the width)
  width? whether m is a function of the width alone on this range
Run from the repository root:  python3 claude/review/checks/m15-13814/fool.py [BITS]
"""
import sys
sys.path[:0] = ["claude/review/checks", "claude/machines"]
from door_13814 import tick, W, barrier
BITS = int(sys.argv[1]) if len(sys.argv) > 1 else 14
M = {
 "ones": lambda i, u: bin(u).count("1"),
 "ones on even cells": lambda i, u: bin(u & 0x55555555555).count("1"),
 "ones on cells with phase+cell even": lambda i, u: bin(u & (0x55555555555 << (i & 1))).count("1"),
 "blocks of ones": lambda i, u: bin(u & ~(u >> 1)).count("1"),
 "zeros below the top": lambda i, u: u.bit_length() - bin(u).count("1"),
 "width": lambda i, u: u.bit_length(),
 "reference barrier": barrier,
}
for name, m in M.items():
    gain = 10**9; t = {BITS - 4: 0, BITS: 0}; byw = {}; fw = True
    for i in range(6):
        k = (i - 3) % 6
        for u in range(1 << BITS):
            x = m(i, u); gain = min(gain, m(k, W[k] + 32 * u) - x)
            j, v = tick(i, u); d = abs(m(j, v) - x)
            for B in t:
                if u < (1 << B) and d > t[B]: t[B] = d
            key = u.bit_length()
            if byw.setdefault(key, x) != x: fw = False
    print(f"{name:36s} gain per restored W >= {gain:2d};  largest tick change {t[BITS-4]:2d} (to {BITS-4} bits), {t[BITS]:2d} (to {BITS} bits);  function of width alone: {fw}")
