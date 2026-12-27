"""Column word of a k-bit prefix: the scan state at the cut as the known low bits run out, one bit per tick (base-six table)."""
import csv, os, sys
__file__ = os.path.abspath(__file__)
def tab(q, b): e = 1494 // 6 ** (2 * q + b) % 6; return e >> 1, e & 1
def column(L, k):
    bits = [L >> i & 1 for i in range(k)]; w = ''
    while bits:
        q = 0; out = []
        for b in bits: q, e = tab(q, b); out.append(e)
        w += 'ABC'[q]; bits = out[1:]
    return w
def classes(k):
    d = {}
    for L in range(1 << k): d.setdefault(column(L, k), []).append(L)
    return d
if __name__ == '__main__':
    ok = all(column(int(r['a']), 6) == r['column_a'] and column(int(r['b']), 6) == r['column_b'] for r in csv.DictReader(open(__file__.rsplit('claude/review', 1)[0] + 'results/rigidity1494/six-bit-pairs.csv')))
    print("cut-6 columns equal Codex's:", ok, "| classes at cuts 1..14:", [len(classes(k)) for k in range(1, 15)])
    for f in sys.argv[1:]:
        k = int(f.split('_')[1].split('.')[0]); v = [tuple(map(int, l.split())) for l in open(f)]
        same = {(a, b) for a, b, *_ in v if column(a, k) == column(b, k)}; free = {(a, b) for a, b, s, w, n in v if s == 0}
        op = [(a, b) for a, b, s, w, n in v if s == 2]
        print(f"{f}: pairs {len(v)}, same column {len(same)}, closed {len(free)}, past the cap {sum(x[2] == 1 for x in v)}, undecided {len(op)}; every same-column pair closed: {same <= free}; closed pairs with different columns: {len(free - same)}; widest closed same-column {max([x[3] for x in v if (x[0], x[1]) in same] or [0])}")
