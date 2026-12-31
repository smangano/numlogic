"""The three tables D2.22a left undecided, in its own language. LP weights as term lists, checked by priced.check and by Lean
through the PR's own renderer. Also the size rank such a formula would have had.
Run from orbit-evolution-lab with Lean on PATH: python3 -B -S ../claude/review/checks/oel-d222/three.py"""
import sys
from math import comb
from pathlib import Path
sys.path.insert(0, str(Path.cwd()))
from oel import d222lean, d222search as S, d222tasks, priced, scanner
A = {9450: (2, {"one:last=1": 2, "end:state=1": 2, "zero:state=2": 2}),
     14252: (2, {"one:last=1": 2, "end:state=0": 2, "zero:state=1": 2}),
     14235: (1, {"one:last=1": 1, "zero:state=0": 2, "end:state=0": 4, "zero:state=1": 2, "end:state=1": 2})}
def ok(T, terms, g):
    try:
        a = S.compile_price(T, terms, g); b = priced.produce(T, a, max_states=24); priced.check(T, a, b, max_states=24); return a
    except ValueError: return None
certs = []
for c, (g, w) in A.items():
    T = scanner.table(d222tasks.rows(c)); terms = [t for t, k in w.items() for _ in range(k)]
    assert ok(T, terms, g), c
    # shrink greedily, then report the size
    changed = True
    while changed:
        changed = False
        for i in range(len(terms)):
            if ok(T, terms[:i] + terms[i+1:], g): terms = terms[:i] + terms[i+1:]; changed = True; break
    before = 2 * sum(comb(29 + s - 1, s) for s in range(len(terms)))
    print(c, "stride", g, "terms", terms, "| size", len(terms), "| proposals of smaller size:", f"{before:,}")
    certs.append((f"D222.R{c}", d222lean._price(c, ok(T, terms, g))))
d222lean._compile(d222lean._source(certs), [n for n, _ in certs], "import D222Exclusion\nnamespace D222\ntheorem dummy : True := trivial\nend D222\n", ["D222.dummy"])
print("Lean checked ceiling and repetition for", [n for n, _ in certs])
