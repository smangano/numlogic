"""PR 30's Random generator with one change: a proposal that a probe already
refutes is not sent to a fresh checking process.

Run from orbit-evolution-lab/ on the M12 branch:
  python3 -B ../claude/review/checks/pr30_fast_probe.py 6 321 25902 17262 315 ...
Probes are the 12 frozen ones plus range(40, 300, 7)."""
import sys, json, collections, random, time
sys.path.insert(0, "../claude/machines"); sys.path.insert(0, ".")
from show import dec
from oel import engine
from oel.generate import Search
from oel.interpreter import ResourceLimit
from oel.shapes import translate
from oel.scanner import table
plan = json.load(open("protocol/calibration.json"))
probes = plan["probes"] + list(range(40, 300, 7))
secs = float(sys.argv[1])
for code in [int(a) for a in sys.argv[2:]]:
    T = dec(code, 3)
    rows = table([list(T[q, b]) for q in range(3) for b in (0, 1)])
    search = Search("Random", random.Random(1203), ())
    t0 = time.process_time(); n = 0; c = collections.Counter(); win = None; lean = []
    while time.process_time() - t0 < secs and win is None:
        item = search.draw(); n += 1
        tree = item["tree"]
        cand = translate(tree, rows)
        if cand is None:
            c["unsupported"] += 1; continue
        item.update(signature=[], survived=0)
        try:
            w = engine._sample(tree, rows, probes, item)
        except ResourceLimit:
            c["resource"] += 1; continue
        if w is not None:
            c[cand["method"] + " refuted by probe"] += 1; continue
        try:
            engine.evaluate_proposal(rows, item, plan["probes"])
        except Exception as e:
            c[cand["method"] + " survived, checker needs Lean"] += 1; lean.append(tree); continue
        c[cand["method"] + " survived, " + item["verdict"]] += 1
        if item["verdict"] == "verified":
            win = (n, round(time.process_time() - t0, 2), json.dumps(tree)[:160])
    print(code, "proposals", n, "win" if win else "no proof", win or "", dict(c))
