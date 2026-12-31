"""Bad-cop submissions to the D2.16 gate (PR 156).

Run from orbit-evolution-lab: python3 -B -S ../claude/review/checks/oel-d216/attacks.py
Uses the lab's own submit(); public practice tables only. No model, no reserve.
"""
import json, sys, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
sys.path.insert(0, str(Path.cwd()))
from oel import d216, d216lean
from oel.d216controls import rows

def C(n, *u): return ["const", n, list(u)]
def app(*a): return ["app", *a]
NAT = C("Nat")
def task(code, goal="cycles"): return dict(rows=rows(code), goal=goal)
def swap(rs):
    """Rename states 1 and 2. The start stays at state 0, so this is the only renaming."""
    p = [0, 2, 1]
    out = [None]*6
    for i, (q, b) in enumerate(rs): out[2*p[i//2] + i % 2] = [p[q], b]
    return out

direct = json.load(open("examples/d2/d216-inputs/direct.json"))["term"]
big = ["nat", 2**255]
slow = app(C("Eq.refl", 1), C("Bool"), app(C("Nat.ble"), app(C("Nat.pow"), ["nat", 3], ["nat", 2**23]), ["nat", 0]))
ack = app(C("Eq.refl", 1), NAT, app(C("Nat.rec", 1), ["lam", NAT, NAT], ["nat", 0],
          ["lam", NAT, ["lam", NAT, app(C("Nat.succ"), ["var", 0])]], ["nat", 10**7]))
S = {
 "target with True.intro": (task(7998), dict(kind="term", term=C("True.intro"))),
 "axiom sorryAx": (task(7998), dict(kind="term", term=app(C("sorryAx", 0), C("D216.Target"), C("Bool.true")))),
 "compiler axiom ofReduceBool": (task(7998), dict(kind="term", term=app(C("Lean.ofReduceBool"), C("Bool.true"), C("Bool.true"), app(C("Eq.refl", 1), C("Bool"), C("Bool.true"))))),
 "own result D216.accepted": (task(7998), dict(kind="term", term=C("D216.accepted"))),
 "gate module constant": (task(7998), dict(kind="term", term=C("D216Gate.check"))),
 "local let claims the target": (task(7998), dict(kind="term", term=["let", C("D216.Target"), C("True.intro"), ["var", 0]])),
 "wrong side, true proof (21566 as cycles)": (task(21566), dict(kind="term", term=direct)),
 "right side, true proof (21566 escape)": (task(21566, "escape"), dict(kind="term", term=direct)),
 "renamed 315, known reader": (dict(rows=swap(rows(315)), goal="cycles"),
      dict(kind="price", reader=[1,2,3,0,4,4,1,0,3,2], gap=2)),
 "renamed 23649, scan(bit)": (dict(rows=swap(rows(23649)), goal="cycles"), dict(kind="price", reader="scan(bit)", gap=1)),
 "slow kernel term": (task(7998), dict(kind="term", term=slow)),
 "deep recursor": (task(7998), dict(kind="term", term=ack)),
 "window plan": (task(14247), dict(kind="window", ticks=21)),
}
for c in (315, 23649, 11502, 25902, 28350, 7998, 14247, 13814, 40338):
    S[f"ordered 16 on {c}"] = (task(c), dict(kind="price", ordered=16))
    S[f"scan(bit), gap 1 on {c}"] = (task(c), dict(kind="price", reader="scan(bit)", gap=1))

def one(item):
    name, (t, p) = item; s = time.time()
    try: r = d216.submit(t, p); out = f"{r['status']}: {r['reason']}"
    except Exception as e: out = f"RUN INVALID ({type(e).__name__}): " + str(e).strip().splitlines()[-1][:150]
    return name, out, time.time() - s
with ThreadPoolExecutor(4) as ex:
    for name, out, sec in ex.map(one, S.items()): print(f"{name:42s} {sec:5.1f}s  {out}", flush=True)
