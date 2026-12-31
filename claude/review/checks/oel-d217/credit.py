"""What the record says about a decoy lemma, and about a proof whose solver plan settles the table by itself.
Run from orbit-evolution-lab: python3 -B -S ../claude/review/checks/oel-d217/credit.py"""
import copy, json, sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
sys.path.insert(0, str(Path.cwd()))
from oel import d217
I = Path("examples/d2/d217-inputs"); task = json.loads((I/"315.json").read_text())
bridge = json.loads((I/"bridge.json").read_text())
decoy = copy.deepcopy(bridge)
decoy["lemmas"].insert(0, dict(name="discovery", params=[["x", "Nat"]], type="x <= x+1", proof=[["omega"]]))
def go(p):
    r = d217._check(task, p[1]); return p[0], r
with ThreadPoolExecutor(3) as ex:
    for name, r in ex.map(go, [("bridge as published", bridge), ("bridge with an unused lemma", decoy), ("the sketch alone, no lemmas", bridge["using"])]):
        print(f"{name}: {r['status']} | {r['reason']} | keys {sorted(r)}")
