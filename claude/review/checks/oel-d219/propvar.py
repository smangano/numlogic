"""Which true lemmas stop the D2.18 audit, and does a wrapper that says 'h implies h' survive deletion?
Run from orbit-evolution-lab: python3 -B -S ../claude/review/checks/oel-d219/propvar.py"""
import copy, sys, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
sys.path.insert(0, str(Path.cwd()))
from oel import d217, d218, d219
ex = {k: (t, p) for k, _, t, p, _ in d218.examples()}
task, bridge = ex["bridge"]; ctask, clock = ex["clock"]
def add(p, l, wrap=None):
    p = copy.deepcopy(p); p["lemmas"].append(l)
    if wrap: p["proof"][-1] = ["exact", wrap.format(p["proof"][-1][1])]
    else: p["proof"].insert(0, ["have", "idle", "fact(True,trivial)"])
    return p
same = dict(name="insight", params=[["h", "Cycles(code)"]], type="Cycles(code)", proof=[["exact", "h"]])
prop = dict(name="fact", params=[["p", "Prop"], ["h", "p"]], type="p", proof=[["exact", "h"]])
def go(c):
    s = time.time()
    try:
        r = c[1](*c[2:]); a = r.get("audit", {})
        out = f"{r['status']}, replacements {a.get('replacements')}, deletions {[(d['name'], d['status']) for d in r.get('deletions', [])]}"
    except Exception as e: out = f"raised {type(e).__name__}: " + str(e).strip().splitlines()[-1][:200]
    return c[0], out, time.time() - s
if __name__ == "__main__":
    cases = [("wrapper on Cycles(code), full D2.19", d219.submit, task, add(bridge, same, "insight({})")),
             ("lemma over any p, D2.17 proofs command", d217.submit, task, add(bridge, prop)),
             ("lemma over any p, D2.18 credit command", d218.submit, task, add(bridge, prop)),
             ]
    with ThreadPoolExecutor(3) as pool:
        for n, r, t in pool.map(go, cases): print(f"{n}: {r} ({t:.0f}s)", flush=True)
