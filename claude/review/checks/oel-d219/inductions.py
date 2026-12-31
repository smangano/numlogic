"""Which lemmas of the public proof programs prove something by induction? The rest can be inlined away.
Run from orbit-evolution-lab: python3 -B -S ../claude/review/checks/oel-d219/inductions.py"""
import json, sys
from pathlib import Path
sys.path[:0] = [str(Path.cwd()), str(Path(__file__).resolve().parents[1] / "oel-d217")]
from oel import d217controls, d218phase
import shut29132
def inductive(x): return type(x) is list and ((bool(x) and x[0] in ("induct", "strong")) or any(map(inductive, x)))
P = {"clock": d217controls.clock(), "7998 half": d217controls.half(), "40338": d218phase.program(), "29132": shut29132.P}
for n in ("bridge", "escape"): P[n] = json.loads(Path(f"examples/d2/d217-inputs/{n}.json").read_text())
for n, p in P.items():
    ind = [l["name"] for l in p["lemmas"] if inductive(l["proof"])]
    text = json.dumps(p["lemmas"]) + json.dumps(p["proof"])
    print(f"{n}: {len(p['lemmas'])} lemmas, {len(p['defs'])} definitions, by induction {len(ind)}: {ind}")
