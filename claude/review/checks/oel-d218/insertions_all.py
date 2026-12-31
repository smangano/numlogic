"""Run the block-insertion search of enumerate40338.py on every eligible scanner table. No Lean.
Run anywhere: python3 insertions_all.py CODE [CODE ...]"""
import sys, time
from concurrent.futures import ProcessPoolExecutor
from enumerate40338 import insertions
def job(c):
    t = time.time(); return c, {m: insertions(c, m, 3, 32) for m in (1, 2, 3)}, time.time() - t
if __name__ == "__main__":
    with ProcessPoolExecutor(4) as ex:
        for c, r, t in ex.map(job, map(int, sys.argv[1:])):
            print(c, {m: len(v) for m, v in r.items()}, f"{t:.1f}s", "first:", next((str(v[0]) for v in r.values() if v), "-"), flush=True)
