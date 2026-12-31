"""29132 has a small finite-state price. Find every one with at most four reader states, check the first in Lean.
Run from orbit-evolution-lab: python3 -B -S ../claude/review/checks/oel-d217/price29132.py"""
import sys, time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
sys.path[:0] = [str(Path.cwd()), str(Path(__file__).parent)]
import shut29132 as S
from oel import d213, d213fit, d216, scanner
table = scanner.table(S.ROWS); d216.PRACTICE = d216.PRACTICE | {S.CODE}
def job(x):
    i, sh, g = x
    if any(d213fit._dominated(sh, a, b) for a, b in d213fit._gains(table, g)): return None
    a = d213fit.fit(S.ROWS, sh, g)
    return a and (i, sh, g, a)
if __name__ == "__main__":
    s = time.time(); jobs = []
    for i, (sh, _) in enumerate(d213._ordered(), 1):
        if len(sh) > 8: break
        jobs += [(i, tuple(sh), g) for g in (1, 2)]
    with ProcessPoolExecutor(4) as ex: hits = [h for h in ex.map(job, jobs, chunksize=40) if h]
    print(f"{len(jobs)} solver questions, {len(hits)} fit, {time.time()-s:.0f}s", flush=True)
    for i, sh, g, a in hits:
        print(f"reader number {i}, {len(sh)//2} states, stride {g}: {a}", flush=True)
        def P(x):
            q = t = 0
            while x: t += a["pay"][2*q+(x&1)]; q = a["next"][2*q+(x&1)]; x >>= 1
            return t + a["end"][q]
        bad = [x for x in range(1 << 14) if P(scanner.orbit(table, x, g)[-1]) > P(x)]
        print("  sweep below 2^14, violations:", bad[:3], "| P(0..8):", [P(x) for x in range(9)], flush=True)
    i, sh, g, a = hits[0]
    r = d216._check(dict(rows=S.ROWS, goal="cycles"), dict(kind="price", reader=list(sh), gap=g))
    print("gate on the first:", r["status"], r["reason"], f"{time.time()-s:.0f}s")
