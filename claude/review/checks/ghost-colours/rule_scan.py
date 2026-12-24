# Exhaustive scan of all two-colour ghost rules with the exact window LP (wlp.py) on ALL coloured tapes.
# usage: rule_scan.py START m p g [part nparts]     prints every rule for which a count exists, then a summary line
import sys, itertools, time
from wlp import feasible
start, m, p, g = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
part, nparts = (int(sys.argv[5]), int(sys.argv[6])) if len(sys.argv) > 6 else (0, 1)
t0 = time.time(); n = 0; hits = []
for i, bits in enumerate(itertools.product('01', repeat=12)):
    if i % nparts != part: continue
    rule = ''.join(bits); n += 1
    ok, H, w = feasible(start, 2, rule, m, p, g)
    if ok: hits.append(rule); print("FEASIBLE", rule, "H=%.3f" % H, flush=True)
print(f"start {start} window {m} clock {p} state {g}: part {part} of {nparts}, {n} rules tried, {len(hits)} feasible ({time.time()-t0:.0f}s)")
