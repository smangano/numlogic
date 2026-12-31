"""Longer blocks (up to 6 digits behind up to 4 low digits) on the seven open representatives and three solved ones. No Lean."""
import time
from concurrent.futures import ProcessPoolExecutor
from enumerate40338 import insertions
def job(c):
    t = time.time(); return c, [len(insertions(c, m, 6, 32)) for m in (1, 2, 3, 4)], time.time() - t
if __name__ == "__main__":
    with ProcessPoolExecutor(4) as ex:
        for r in ex.map(job, (40338, 13814, 14247, 1494, 14031, 1611, 11286, 20358, 23643, 28724)): print(r[0], r[1], f"{r[2]:.1f}s", flush=True)
