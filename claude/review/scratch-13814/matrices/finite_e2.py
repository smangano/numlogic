"""Finite check E, part 2: the scan-state sequence along the W crystal, and a brute-force sweep over widths."""
import builtins
_p = builtins.print; builtins.print = lambda *a, **k: None
from lemmas import crystal
builtins.print = _p
from srs import F, Q, NX
from lodd import encode
# scanner states cell by cell along the crystal at each phase (start state q_i at cell 0)
for i in range(6):
    u = crystal(i, 120); s = 'AB'[Q[i]]; seq = []
    for j in range(120):
        seq.append(s); s = NX[(s, str((u >> j) & 1))][0]
    per10 = all(seq[j] == seq[j + 10] for j in range(100))
    print(f"phase {i}: states along the crystal {''.join(seq[:20])}  period 10 from cell 0: {per10}")
# sweep: every phase, every width 8..400, every top-3 pattern that is defect-free
worst_gain = 0; worst_trans = 0; count = 0; notper = 0
for i in range(6):
    for n in range(8, 401):
        for top3 in range(4, 8):
            u0 = crystal(i, n - 3) | (top3 << (n - 3))
            if encode(i, u0) is None: continue
            count += 1; seen = {}; ii, u = i, u0; t = 0
            while (ii, u) not in seen and t < 200:
                seen[(ii, u)] = t; u = F(u ^ Q[ii]); ii = (ii + 1) % 6; t += 1
                worst_gain = max(worst_gain, u.bit_length() - n)
            if (ii, u) not in seen: notper += 1
            else: worst_trans = max(worst_trans, seen[(ii, u)])
print(f"sweep: {count} tapes (crystal + 3 top cells, widths 8..400): not periodic within 200 ticks {notper}, longest transient {worst_trans}, largest width gain {worst_gain}")
