"""Are the two defect-removing head composites strict under a max-plus certificate?
   jump:        B 0 0 1 -> 1 0 1 A      (B fills a frozen-position zero, next cell 0, next 1)
   triple zero: B 0 0 0 -> 1 0 0 C
Also list every composite of 2..4 tape letters that is strict."""
import sys, json, itertools
from check import mm, ge, gt
from srs import NX
def prod(M, w):
    out = None
    for ch in w: out = M[ch] if out is None else mm(out, M[ch])
    return out
def run(s, bits):
    out = ''
    for b in bits:
        n, o = NX[(s, b)]; out += o; s = n
    return out + s
def status(M, lhs, rhs):
    a, b = prod(M, lhs), prod(M, rhs); D = len(a)
    weak = all(ge(a[i][j], b[i][j]) for i in range(D) for j in range(D))
    strict = all(gt(a[i][j], b[i][j]) for i in range(D) for j in range(D))
    return weak, strict
for f in sys.argv[1:]:
    cert = json.load(open(f)); M = cert["M"]
    print(f)
    for lhs in ("B001", "B000"):
        rhs = run(lhs[0], lhs[1:]); print("  ", lhs, "->", rhs, "weak, strict =", status(M, lhs, rhs))
    for n in (1, 2, 3, 4):
        st = []
        for s in "ABC":
            for bits in itertools.product("01", repeat=n):
                lhs = s + ''.join(bits); rhs = run(s, bits); w, x = status(M, lhs, rhs)
                assert w
                if x: st.append(lhs + "->" + rhs)
        print(f"   strict composites with {n} tape letters:", st)
