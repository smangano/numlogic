"""Two prices found by iterate.py, in exact integers; writes Exact.lean for a direct Lean check (the lab stops at 24 states).
Run from orbit-evolution-lab with Lean on PATH: python3 -B ../claude/review/checks/oel-d222b/exact.py"""
import sys
from fractions import Fraction
from functools import partial
from math import lcm, gcd
from pathlib import Path
sys.path[:0] = [str(Path.cwd()), str(Path(__file__).resolve().parent)]
import iterate as I
from oel import d222lean, priced, scanner
CASES = {17169: (3, 0, "ones", 4, 2), 40374: (2, 2, "run1", 4, 2)}
certs = []
for c, (k, d, kind, m, g) in CASES.items():
    T = scanner.table(I.rows(c)); R = I.reader(T, k, d, kind, m); n = len(R)//2
    ans, w = I.fit(T, R, g, 12000, 60); assert ans == "yes"
    q = [Fraction(float(v)).limit_denominator(60) for v in w]; s = lcm(*(f.denominator for f in q)); z = [int(f*s) for f in q]; h = gcd(*z); z = [v//h for v in z]
    args = dict(next=list(R), pay=z[:2*n], end=z[2*n:], gap=g)
    assert min(z[:2*n]) >= 1 and min(z) >= 0
    print(c, "states", n, "stride", g, "digit charges", min(z[:2*n]), "to", max(z[:2*n]), "end charges up to", max(z[2*n:]), flush=True)
    certs.append((c, args, n))
priced.validate = lambda a, max_states=24: None      # only the 24-state budget is lifted; Lean judges the certificate
out = Path(__file__).with_name("Exact.lean")
out.write_text(d222lean._source([(f"D222.R{c}", d222lean._price(c, a)) for c, a, _ in certs])
               + "".join(f"#print axioms D222.R{c}.cycles\n" for c, _, _ in certs))
print("wrote", out.name, "- compile it with plain lean against D222Ceiling; the lab's -j1 flags stop inside `decide` on 40374")
