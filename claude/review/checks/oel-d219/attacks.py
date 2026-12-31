"""Try to break the D2.19 deletion test and obligation accounting. Offline, public controls only.
Run from orbit-evolution-lab: python3 -B -S ../claude/review/checks/oel-d219/attacks.py"""
import copy, json, sys, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
sys.path.insert(0, str(Path.cwd()))
from oel import d219, d219controls, d219goals, d218
from oel.d216controls import rows
from oel.d217controls import lemma
ex = {k: (t, p) for k, _, t, p, _ in d218.examples()}
task315, bridge = ex["bridge"]; T = dict(rows=rows(7998), goal="cycles")
parent, (first, second) = d219controls.half()
# 1. A lemma that says "p implies p", wrapped around the whole final expression.
wrap = copy.deepcopy(bridge)
wrap["lemmas"].append(dict(name="insight", params=[["p", "Prop"], ["h", "p"]], type="p", proof=[["exact", "h"]]))
assert wrap["proof"][-1][0] == "exact"
wrap["proof"][-1] = ["exact", f"insight(infer,{wrap['proof'][-1][1]})"]
# 2. Pad the premise with a triviality and a repeated claim.
step, order = parent["assuming"].split(" & ")
pad = copy.deepcopy(parent); pad["assuming"] = f"(0==0) & (({step}) & (({step}) & ({order})))"
i = next(i for i, s in enumerate(pad["proof"]) if s[0] == "obtain")
pad["proof"][i] = ["obtain", ["zero", "step", "again", "order"], pad["proof"][i][2]]
leaves = d219goals.obligations(T, pad, None)
trivial = dict(kind="proof", defs=[], lemmas=[], proof=[["rfl"]])
paid = [dict(id=leaves[0]["id"], proposal=trivial), dict(id=leaves[1]["id"], proposal=first)]
swap = [dict(id=leaves[3]["id"], proposal=first)]
# 3. The same two claims after an unrelated lemma is added to the parent.
more = copy.deepcopy(parent); more["lemmas"].append(lemma("extra", [["x", "Nat"]], "x<=x+1", [["omega"]]))
old = [r["id"] for r in d219goals.obligations(T, parent, None)]; new = [r["id"] for r in d219goals.obligations(T, more, None)]
print("same claims, one unrelated lemma added: rendered terms equal:",
      [a["term"] == b["term"] for a, b in zip(d219goals.obligations(T, parent, None), d219goals.obligations(T, more, None))],
      "| ids equal:", [a == b for a, b in zip(old, new)], flush=True)
stale = [dict(id=old[0], proposal=first)]
# 4. A premise one library lemma away from the goal.
near = dict(kind="proof", defs=[], lemmas=[], assuming="allN(lambda x: someN(lambda m: allN(lambda t: run(code,x,t)<=m)))",
            proof=[["intro", "h"], ["exact", "pair(valid,funN(lambda x: repeat_of_bounded(h(x))))"]])
def go(c):
    s = time.time()
    try: r = d219.submit(*c[1:])
    except Exception as e: return c[0], f"raised {type(e).__name__}: {e}", time.time() - s
    return c[0], (f"{r['status']}, coverage {r['coverage']}, shortcut {r['shortcut']}, deletions "
                  f"{[(d['name'], d['status']) for d in r['deletions']]}, audit {r.get('audit', {}).get('replacements')}, "
                  f"claims {[(o['status'], o.get('attempt')) for o in r['obligations']]}"), time.time() - s
if __name__ == "__main__":
    cases = [("1 identity wrapper on 315", task315, wrap), ("2 padded premise, two answers", T, pad, paid),
             ("2b right id, wrong claim", T, pad, swap), ("3 answer carried to the edited parent", T, more, stale),
             ("4 premise = every orbit is bounded", task315, near)]
    with ThreadPoolExecutor(3) as pool:
        for n, r, t in pool.map(go, cases): print(f"{n}: {r} ({t:.0f}s)", flush=True)
