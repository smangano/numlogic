"""Run EVERY named price plan (259 terms x 2 strides) on each practice table, no model.
Solver answers only; no Lean. python3 -B -S ../claude/review/checks/oel-d216/allplans.py"""
import sys, time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
sys.path.insert(0, str(Path.cwd()))
from oel import d213lang, d216plans
from oel.d216controls import rows
def one(code):
    r = rows(code); s = time.time(); seen = set(); wins = []; tried = 0
    for term in d213lang.TERMS:
        shape = d213lang.compile_term(r, term)
        if shape is None or tuple(shape) in seen: continue
        seen.add(tuple(shape))
        for gap in (1, 2):
            tried += 1
            if d216plans.search(r, dict(kind="price", reader=term, gap=gap))["status"] == "candidate": wins.append((term, gap))
            if time.time() - s > 75: return code, len(seen), tried, wins, time.time()-s, "CUT OFF"
    return code, len(seen), tried, wins, time.time()-s, "complete"
with ProcessPoolExecutor(4) as ex:
    for c, n, t, w, s, st in ex.map(one, (7998, 315, 23649, 11502, 25902, 28350, 14247, 13814, 40338)):
        print(f"{c}: {n} distinct memories, {t} plans, {len(w)} fit, first {w[:1]}, {s:.0f}s, {st}", flush=True)
