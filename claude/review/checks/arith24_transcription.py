"""Independent check of PR 17: transcribe the 24 recurrences from notes/small-machine-arithmetic.md
and compare them with the machine simulator on 0..2^14-1. Run from a checkout of
codex/arithmetic-24 at 9ed0ddc or later; edit the two /tmp/a24 paths to that checkout."""
import re, sys
from functools import lru_cache
sys.path.insert(0, "/tmp/a24/claude/machines")
from show import dec, step
TABLE = open("/tmp/a24/notes/small-machine-arithmetic.md").read()
rows = [l for l in TABLE.splitlines() if re.match(r"\| \d+ \| `\d{6}`", l)]
assert len(rows) == 24, len(rows)
def py(cell):
    s = cell.strip().strip("$")
    s = re.sub(r"K_(\d)", r"K(\1)", s)
    s = re.sub(r"(\d)([A-Za-z(])", r"\1*\2", s)
    s = re.sub(r"\bA\b", "A()", s); s = re.sub(r"\bB\b", "B()", s); s = re.sub(r"\bD\b", "D()", s)
    return s
bad = {}
for row in rows:
    cells = [c.strip() for c in row.strip("|").split("|")]
    code = int(cells[0]); base = eval(cells[2].strip("$").replace("(", "(").replace(")", ")"))
    exprs = [py(c) for c in cells[3:7]]
    @lru_cache(maxsize=None)
    def F(x, base=base, exprs=tuple(exprs)):
        if x < 2:
            return base[x]
        n, r = divmod(x, 4); p = n % 2
        A = lambda: 2 * F(2 * n); B = lambda: 2 * F(2 * n + 1); D = lambda: 4 * F(n)
        K = lambda c: 4 * F(n) + 4 - c if n % 2 == 0 else 2 * F(2 * n - 1) + c
        return eval(exprs[r], {"F": F, "A": A, "B": B, "D": D, "K": K, "n": n, "p": p})
    T = dec(code, 3)
    mism = [x for x in range(1 << 14) if F(x) != step(T, 3, x)]
    bad[code] = (len(mism), mism[:3])
print("rows checked:", len(bad), " rows with mismatches on 0..2^14-1:", {c: v for c, v in bad.items() if v[0]})
