"""Review of D2.22b. The guided arm's readers that survive the inputs 0..63: do slightly longer inputs already refute them?
Collect the first readers per table that reach the all-word solver (solver call replaced by a recorder), then test finite samples with an LP.
Run from orbit-evolution-lab: python3 -B ../claude/review/checks/oel-d222b/longer.py"""
import sys, time
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
sys.path.insert(0, str(Path.cwd()))
import numpy as np
from scipy.optimize import linprog
from oel import d222bsplit as sp, d222brun as run, d222tasks, scanner
def refuted(T, shape, g, bits):
    rows = {sp.delta(shape, x, scanner.orbit(T, x, g)[-1]) for x in range(1 << bits)}
    A = np.array(sorted(rows), dtype=float); base = A[:, 0]; A = A[:, 1:]       # width gain equals the sum of edge gains, so charges >= 1 shift by it
    r = linprog(np.zeros(A.shape[1]), A_ub=A, b_ub=-base, bounds=(0, None), method="highs")
    return r.status == 2
def job(c):
    got = []; T = scanner.table(d222tasks.rows(c)); keep = sp.fit
    def record(table, shape, gap, deadline): got.append((shape, gap)); return None
    sp.fit = record
    try: run.arm(d222tasks.rows(c), "guided", 6)
    finally: sp.fit = keep
    pick = got[::max(1, len(got)//25)][:25]; res = Counter(); sizes = [len(s)//2 for s, _ in pick]
    for s, g in pick: res[next((b for b in (6, 7, 8, 9, 10, 11) if refuted(T, s, g, b)), "none below 2^11")] += 1
    return c, len(got), len(pick), (min(sizes), max(sizes)) if sizes else None, dict(sorted(res.items(), key=str))
if __name__ == "__main__":
    tot = Counter()
    with ProcessPoolExecutor(2) as ex:
        for c, n, k, sz, r in ex.map(job, [c for c in sp.CODES if c not in (315, 28706)]):
            tot.update(r); print(c, "survivors", n, "| tested", k, "states", sz, "| first refuted by inputs below 2^b:", r, flush=True)
    print("all", dict(tot))
