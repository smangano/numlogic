"""Table 1494: which narrow rows occur as the row at tick n of an input of exactly n bits, for n up to N?

    python3 -B claude/review/checks/merged-search/wakecover.py 30       about 6 s
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import merged
N = int(sys.argv[1])
U = {bytes([0]): 1}
seen = {}                      # row -> smallest n
by_n = []
for n in range(1, N + 1):
    W = {}
    for u, c in U.items():
        v = merged.step(u, 1)
        W[v] = W.get(v, 0) + c
    rows = set()
    for v in W:
        z, _ = merged.rebuild(v, n)
        rows.add(z)
        seen.setdefault(z, n)
    by_n.append((n, len(W), len(rows)))
    for u, c in U.items():
        v = merged.step(u, 0)
        W[v] = W.get(v, 0) + c
    U = W
print("n, classes, distinct rows at tick n:", " ".join(f"{n}:{c}:{r}" for n, c, r in by_n[11:]))
for w in range(1, 15):
    have = [z for z in seen if z.bit_length() == w]
    total = 1 << (w - 1)
    late = max((seen[z] for z in have), default=0)
    print(f"width {w:2d}: {len(have):5d} of {total:5d} rows are first wakes of inputs up to {N} bits (latest first appearance at n={late})")
