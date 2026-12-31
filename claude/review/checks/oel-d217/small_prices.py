"""Which practice tables have a price with at most four reader states, stride 1 or 2? Solver only, exhaustive.
Run from orbit-evolution-lab: python3 -B -S ../claude/review/checks/oel-d217/small_prices.py 14247 13814 40338"""
import sys, time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
sys.path.insert(0, str(Path.cwd()))
from oel import d213, d213fit, scanner
def rows(c): return [[c // 6**i % 6 // 2, c // 6**i % 6 % 2] for i in range(6)]
def job(x):
    r, i, sh, g = x
    if any(d213fit._dominated(sh, a, b) for a, b in d213fit._gains(scanner.table(r), g)): return None, 0
    return ((i, len(sh)//2, g) if d213fit.fit(r, sh, g) else None), 1
if __name__ == "__main__":
    readers = []
    for i, (sh, _) in enumerate(d213._ordered(), 1):
        if len(sh) > 8: break
        readers.append((i, tuple(sh)))
    with ProcessPoolExecutor(4) as ex:
        for c in map(int, sys.argv[1:]):
            s = time.time()
            out = list(ex.map(job, [(rows(c), i, sh, g) for i, sh in readers for g in (1, 2)], chunksize=40))
            hits = [h for h, _ in out if h]
            print(f"{c}: {len(readers)} readers x 2 strides, {sum(n for _, n in out)} solver calls, {len(hits)} fit, first {hits[:1]}, {time.time()-s:.0f}s", flush=True)
