"""Can a bad direct proposal stop the whole run instead of being rejected?

Run from orbit-evolution-lab: python3 -B -S ../claude/review/checks/oel-d216/invalid.py
The host raises RuntimeError ("invalidates the run") where a rejection is due.
"""
import sys, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
sys.path.insert(0, str(Path.cwd()))
from oel import d216
from oel.d216controls import rows
C = lambda n, *u: ["const", n, list(u)]
app = lambda *a: ["app", *a]
NAT, BOOL, TRUE = C("Nat"), C("Bool"), C("Bool.true")
eq = lambda t, a, b: app(C("Eq", 1), t, a, b)
refl = lambda t, a: app(C("Eq.refl", 1), t, a)
claim = lambda ty, v: ["let", ty, v, C("True.intro")]     # a local fact, then a useless answer
rb = lambda c: app(C("Lean.reduceBool"), c)
loop = lambda n: app(C("Nat.rec", 1), ["lam", NAT, NAT], ["nat", 0],
                     ["lam", NAT, ["lam", NAT, app(C("Nat.succ"), ["var", 0])]], ["nat", n])
T = {
 "ofReduceBool on a constructor": app(C("Lean.ofReduceBool"), TRUE, TRUE, refl(BOOL, TRUE)),
 "reduceBool on a compiled constant": claim(eq(BOOL, rb(C("System.Platform.isWindows")), C("Bool.false")), refl(BOOL, C("Bool.false"))),
 "recursion, 10^4 steps": claim(eq(NAT, loop(10**4), ["nat", 10**4]), refl(NAT, ["nat", 10**4])),
 "recursion, 10^6 steps": claim(eq(NAT, loop(10**6), ["nat", 10**6]), refl(NAT, ["nat", 10**6])),
}
def one(kv):
    s = time.time()
    try: r = d216.submit(dict(rows=rows(7998), goal="cycles"), dict(kind="term", term=kv[1])); out = f"{r['status']}: {r['reason']}"
    except Exception as e: out = "RUN INVALID: " + " ".join(str(e).split())[-230:]
    return kv[0], time.time()-s, out
with ThreadPoolExecutor(4) as ex:
    for n, s, o in ex.map(one, T.items()): print(f"{n:36s} {s:5.1f}s  {o}", flush=True)
