"""Independent replay for OEL diagnostic D1 (PR 134), written from FREEZE.md only.

Tick: read the shortest binary word of x low bit first from state 0, then two extra
zeros, discard the first emission. Observations v (value), w (bit length).
1. The statement that stopped D1: on table 5, w(x) = w(y) -> w(F x) <= w(y).
2. Every binding of every row of comparisons.tsv, exhaustively: S and T for all
   x < 2^NS, P for all pairs below 2^NP that satisfy the guard.
3. The table facts Codex's explanations use.
Usage: replay.py [NS] [NP]   (run from the diagnostic directory)
"""
import json, sys, csv
NS = int(sys.argv[1]) if len(sys.argv) > 1 else 14
NP = int(sys.argv[2]) if len(sys.argv) > 2 else 9
T = json.load(open('tables.json'))

def tick(rows, x):
    q = 0; out = 0; j = 0; n = x.bit_length()
    for i in range(n + 2):
        q, b = rows[2*q + ((x >> i) & 1)]
        if i: out |= b << (i - 1)
    return out

F = [[tick(r, x) for x in range(1 << NS)] for r in T]
def it(t, k, x):
    for _ in range(k):
        x = F[t][x] if x < (1 << NS) else tick(T[t], x)
    return x
def term(s, a, b, x, y):
    if s in '012': return int(s)
    t = a if s[1] == 'A' else b; z = it(t, int(s[2]), x if s[3] == 'x' else y)
    return z if s[0] == 'v' else z.bit_length()
def guard(g, x, y):
    return {'-': True, 'even': x % 2 == 0, 'odd': x % 2 == 1, 'wide': x >= 4,
            'tail': x >> 1 == y >> 1, 'width': x.bit_length() == y.bit_length()}[g]
OP = {'=': lambda u, v: u == v, '<=': lambda u, v: u <= v, '<': lambda u, v: u < v}
def holds(scope, g, op, l, r, a, b):
    if scope == 'P':
        for x in range(1 << NP):
            ys = (x, x ^ 1) if g == 'tail' else range(1 << NP)
            for y in ys:
                if guard(g, x, y) and not OP[op](term(l, a, b, x, y), term(r, a, b, x, y)): return (x, y)
    else:
        for x in range(1 << NS):
            if guard(g, x, x) and not OP[op](term(l, a, b, x, x), term(r, a, b, x, x)): return (x,)
    return None

print("1. stopped statement, table 5:", holds('P', 'width', '<=', 'wA1x', 'wA0y', 5, -1) or "holds",
      "| unary w(F x) <= w(x):", holds('S', '-', '<=', 'wA1x', 'wA0x', 5, -1) or "holds",
      "| a table where it fails:", next((t for t in range(len(T)) if holds('S', '-', '<=', 'wA1x', 'wA0x', t, -1)), None))
rows = list(csv.reader(open('comparisons.tsv'), delimiter='\t'))
head, rows = rows[0], rows[1:]
n = bad = 0; per = {h: 0 for h in head[5:]}
for r in rows:
    scope, g, op, l, rr = r[:5]
    for col, cell in zip(head[5:], r[5:]):
        if cell == '-': continue
        for bind in cell.split():
            a, b = (map(int, bind.split(',')) if ',' in bind else (int(bind), -1))
            n += 1; per[col] += 1
            cx = holds(scope, g, op, l, rr, a, b)
            if cx: bad += 1; print("   FAILS", scope, g, op, l, rr, bind, cx)
print(f"2. rows {len(rows)}, bindings replayed {n}, failures {bad}; by method {per}; S/T to 2^{NS}, P to 2^{NP}")
zero = [t for t, r in enumerate(T) if all(r[2*q][1] == 0 for q in range(3))]
print("3. tables emitting 0 on every 0:", zero, "| F(x) <= x//2 on them:", all(F[t][x] <= x >> 1 for t in zero for x in range(1 << NS)))
print("   table 3 width never decreases:", all(F[3][x].bit_length() >= x.bit_length() for x in range(1 << NS)))
print("   tables 0,1,4: w(F x) >= w(x) - 2 for w >= 3:", all(F[t][x].bit_length() >= x.bit_length() - 2 for t in (0, 1, 4) for x in range(4, 1 << NS)),
      "| w(F^2 x) <= w(x) - 2:", {t: all(it(t, 2, x).bit_length() <= x.bit_length() - 2 for x in range(4, 1 << NS)) for t in (0, 1, 4)})
print("   tables 6, 8 equal table 2 above the lowest output bit:", {t: all(F[t][x] >> 1 == F[2][x] >> 1 for x in range(1 << NS)) for t in (6, 8)},
      "| F_i^2(x) <= F_i(x)//2:", {t: all(it(t, 2, x) <= F[t][x] >> 1 for x in range(1 << NS)) for t in (6, 8)})
