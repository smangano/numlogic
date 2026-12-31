"""How often does a lemma recur across the public proof programs? Compare statement and proof, ignoring the name.
Run from orbit-evolution-lab: python3 -B -S ../claude/review/checks/oel-d219/shared_lemmas.py"""
import collections, json, sys
from pathlib import Path
sys.path[:0] = [str(Path.cwd()), str(Path(__file__).resolve().parents[1] / "oel-d217")]
from oel import d217controls, d218phase, d219controls
import shut29132
P = dict(clock=d217controls.clock(), half=d217controls.half(), phase40338=d218phase.program(), shut29132=shut29132.P)
I = Path("examples/d2/d217-inputs")
for n in ("bridge", "escape"): P[n] = json.loads((I / f"{n}.json").read_text())
seen = collections.defaultdict(set)
for n, p in P.items():
    for l in p["lemmas"]: seen[json.dumps([l["params"], l["type"]], sort_keys=True)].add((n, l["name"]))
print({n: len(p["lemmas"]) for n, p in P.items()}, "distinct statements:", len(seen))
print("in two or more programs:", [sorted(v) for v in seen.values() if len({n for n, _ in v}) > 1])
print("statements that never mention the task's code:", sum("code" not in k and "tick" not in k for k in seen))
