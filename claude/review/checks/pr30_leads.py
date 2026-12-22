"""Run from orbit-evolution-lab/ on the M12 branch (f73c36c):
  python3 -B ../claude/review/checks/pr30_leads.py 10000 1494 315
Counts distinct Random proposals and distinct behaviours on 50 probes, and
retests every proposal that survives the probes on all seeds below 2^11."""
import sys, json, collections, random, time
sys.path.insert(0, "../claude/machines"); sys.path.insert(0, ".")
from show import dec
from oel import engine
from oel.generate import Search, canonical
from oel.interpreter import ResourceLimit
from oel.shapes import translate
from oel.scanner import table
probes = [0, 1, 2, 3, 4, 5, 7, 8, 13, 16, 31, 37] + list(range(40, 300, 7))
big = list(range(0, 1 << 11))
ndraw = int(sys.argv[1])
for code in [int(a) for a in sys.argv[2:]]:
    T = dec(code, 3)
    rows = table([list(T[q, b]) for q in range(3) for b in (0, 1)])
    search = Search("Random", random.Random(1203), ())
    trees, sigs, surv = set(), set(), {}
    curve = []
    for n in range(1, ndraw + 1):
        tree = search.draw()["tree"]
        key = canonical(tree); new = key not in trees; trees.add(key)
        if n in (1000, 3000, 10000, 30000): curve.append((n, len(trees)))
        if not new: continue
        cand = translate(tree, rows)
        item = dict(signature=[], survived=0)
        try:
            w = engine._sample(tree, rows, probes, item)
        except ResourceLimit:
            continue
        except Exception:
            continue
        sigs.add((tree[-1][0], tuple(item["signature"])))
        if w is None:
            item2 = dict(signature=[], survived=0)
            try:
                w2 = engine._sample(tree, rows, big, item2)
            except Exception as e:
                w2 = "limit"
            surv[key] = (cand["method"] if cand else "unsupported", w2)
    c = collections.Counter((k, "holds below 2^11" if w is None else "fails later") for k, w in surv.values())
    print(code, "distinct trees", curve, "distinct probe behaviours", len(sigs), "| survived 50 probes:", dict(c))
    for key, (k, w) in surv.items():
        if w is None:
            print("   LEAD", k, key[:230])
