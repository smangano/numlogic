"""First small price (at most four reader states, stride 1 or 2) on the other tables with a D2.20 counter. Solver only, no Lean."""
import sys, time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
sys.path.insert(0, str(Path.cwd()))
from oel import d213, d213fit, scanner
def rows(c): return [[c // 6**i % 6 // 2, c // 6**i % 6 % 2] for i in range(6)]
def job(c):
    T = rows(c); t = time.time(); dom = {}
    for i, (sh, _) in enumerate(d213._ordered(), 1):
        if len(sh) > 8: return c, None, time.time() - t
        for g in (1, 2):
            gains = d213fit._gains(scanner.table(T), g)
            if not any(d213fit._dominated(sh, a, b) for a, b in gains) and d213fit.fit(T, tuple(sh), g):
                return c, (i, len(sh)//2, g), time.time() - t
if __name__ == "__main__":
    with ProcessPoolExecutor(4) as ex:
        for c, h, t in ex.map(job, map(int, sys.argv[1:])): print(c, "reader, states, stride:", h, f"{t:.1f}s", flush=True)
