"""Every (width, limit) setting of the D2.20 counter plan, on 40338 and on the open tables. No Lean."""
import sys, time
from pathlib import Path
sys.path.insert(0, str(Path.cwd()))
from oel import d220search as S
def rows(c): return [[c // 6**i % 6 // 2, c // 6**i % 6 % 2] for i in range(6)]
for c in (40338, 13814, 14247, 315, 1494, 14031, 18015, 1611, 11286, 20358, 23643, 28707, 28724):
    t = time.time(); out = {}
    for m in (1, 2, 3):
        for j in (1, 2, 3):
            tr = S.search(rows(c), dict(kind="counter", width=m, limit=j, pick=0))["trace"][0]
            out[m, j] = (len(tr["blocks"]), tr["fits"])
    print(c, {k: v for k, v in out.items() if any(v)} or "nothing at any setting", f"{time.time()-t:.2f}s all nine", flush=True)
