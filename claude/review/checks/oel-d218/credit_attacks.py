"""Can a proof earn a good D2.18 audit without earning it? Offline, public controls only.
Run from orbit-evolution-lab: python3 -B -S ../claude/review/checks/oel-d218/credit_attacks.py"""
import copy, sys, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
sys.path.insert(0, str(Path.cwd()))
from oel import d217, d218, d218phase
from oel.d217controls import lemma
ex = {k: (t, p) for k, _, t, p, _ in d218.examples()}
task315, bridge = ex["bridge"]; task40, phase = ex["phase"]
decoy = lemma("discovery", [["x", "Nat"]], "run(code,x,0)==x", [["rfl"]])
idle = copy.deepcopy(bridge); idle["lemmas"].append(decoy)
idle["proof"] = [["have", "idle", "discovery(0)"], *idle["proof"]]
goal = dict(kind="proof", defs=[], lemmas=[decoy], assuming="Cycles(code)",
            proof=[["intro", "h"], ["have", "idle", "discovery(0)"], ["exact", "h"]])
void = dict(goal, assuming="False", proof=[["intro", "h"], ["exact", "False.elim(h)"]], lemmas=[])
# Same 40338 program, but the height never stops at the frozen zero: it just counts digits.
width = copy.deepcopy(phase); n = 0
for d in width["defs"]:
    if d["name"] == "heightRead":
        assert d["value"] == "(1-k*(1-b))*(1+tail(1-k))"; d["value"] = "(1-0*(k*(1-b)))*(1+tail(1-k))"; n += 1
assert n == 1
cases = [("315 bridge, decoy bound by an unused have", task315, idle), ("315, assume the goal", task315, goal),
         ("315, assume False", task315, void), ("40338 as published", task40, phase),
         ("40338 with digit count in place of height", task40, width)]
def go(c):
    s = time.time(); r = d217._check(c[1], c[2], credit=True); return c, r, time.time() - s
if __name__ == "__main__":
    with ThreadPoolExecutor(3) as pool:
        for (name, _, p), r, t in pool.map(go, cases):
            a = r.get("audit", {}); rep = a.get("replacements", {}); names = {l["name"] for l in p["lemmas"]}
            print(f"{name}: {r['status']}, lemmas used {len(names & set(a.get('dependencies', [])))}/{len(names)}, "
                  f"replaceable {sum(v == 'proved' for v in rep.values())}, discovery: {rep.get('discovery', '-')}, {t:.0f}s | {r['reason'][:160]}", flush=True)
