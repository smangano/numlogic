"""Do the lab's own plans settle 29132, and does my proof fail where it should? Offline, solved public table.
Run from orbit-evolution-lab: python3 -B -S ../claude/review/checks/oel-d217/controls29132.py"""
import copy, sys, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
sys.path[:0] = [str(Path.cwd()), str(Path(__file__).parent)]
import shut29132 as S
from oel import d213, d213fit, d213lang, d216, d216plans, d217, d217lang, d217lock, d217window, scanner
r, table = S.ROWS, scanner.table(S.ROWS)
tr = d217lang.compile_proof(S.P, scanner=True)
c = d217lang._Compiler(True)
for d in S.P["defs"]: c.declaration("def", d)
for l in S.P["lemmas"]: c.declaration("lemma", l)
c.declaration("goal", S.P["proof"])
print(f"program: {len(S.P['lemmas'])} lemmas of 24, {4096-c.budget} of 4096 budget, {len(d216._encode(S.P))} bytes, {sum(len(t['lines']) for t in tr)} proof lines")
seen = set(); fits = 0
for term in d213lang.TERMS:
    sh = d213lang.compile_term(r, term)
    if sh and tuple(sh) not in seen:
        seen.add(tuple(sh))
        for g in (1, 2): fits += d216plans.search(r, dict(kind="price", reader=term, gap=g))["status"] == "candidate"
print(f"named price plans: {len(seen)} memories x 2 strides, {fits} fit")
n = fits = z = 0
for sh, _ in d213._ordered():
    if len(sh) > 8: break
    n += 1
    for g in (1, 2):
        if any(d213fit._dominated(sh, x, y) for x, y in d213fit._gains(table, g)): continue
        z += 1; fits += d213fit.fit(r, sh, g) is not None
print(f"every reader up to four states: {n} x 2 strides, {z} solver calls, {fits} fit")
print("windows 1..4:", [d217window.search(r, dict(kind="window", gap=g))["status"] for g in (1, 2, 3, 4)])
print("locks:", [(w, p) for w in range(1, 7) for p in range(1, 7) if d217lock.search(r, dict(kind="lock", width=w, period=p))["status"] == "candidate"])
bad = copy.deepcopy(S.P)
for l in bad["lemmas"]:
    if l["name"] == "door": l["type"] = "d%2 == 0"
gone = copy.deepcopy(S.P); gone["lemmas"] = [l for l in gone["lemmas"] if l["name"] != "block"]
def go(x):
    name, rows, p = x; a = d217._check(dict(rows=rows, goal="cycles"), p); return f"{name}: {a['status']}, {a['reason'].splitlines()[0][:150]}"
d216.PRACTICE = d216.PRACTICE | {S.CODE}
R7998 = [[7998 // 6**i % 6 // 2, 7998 // 6**i % 6 % 2] for i in range(6)]
with ThreadPoolExecutor(2) as ex:
    for x in ex.map(go, [("door stated for the wrong parity", r, bad), ("lemma block removed", r, gone), ("same program on 7998", R7998, S.P)]): print(x)
