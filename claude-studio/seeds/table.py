"""Merge minseed outputs into one table and analyse growth.  usage: table.py out-*.txt"""
import sys, math
best = {}
for f in sys.argv[1:]:
    for line in open(f):
        p = line.split()
        if len(p) == 3 and p[0].isdigit() and p[2] == "exact":
            n, w = int(p[0]), int(p[1], 16)
            assert best.setdefault(n, w) == w, (n, f)
def run(w):
    bits = []
    while w % 8 in (0, 7):
        bits.append(1 if w % 8 == 7 else 0); w = (9 * w + bits[-1]) // 8
    return bits
# brute force for small n, as an independent check
w, need = 1, 1
small = {}
while need <= 14:
    L = len(run(w))
    while need <= L and need <= 14:
        small[need] = w; need += 1
    w += 1
for n, v in small.items():
    if n in best: assert best[n] == v, (n, best[n], v)
    best[n] = v
rows = []
for n in sorted(best):
    w = best[n]; b = run(w)
    assert len(b) >= n and (n == 1 or len(run(w)) >= n)
    rows.append((n, w, len(b), math.log2(w), math.log2(w) - 2 * n, "".join(map(str, b))))
print("| Pairs n | Least w | Least odd input 2w-5 | Pairs it survives | log2 w | log2(w / 4^n) |")
print("| ---: | ---: | ---: | ---: | ---: | ---: |")
for n, w, L, lg, d, bits in rows:
    print(f"| {n} | {w:,} | {2*w-5:,} | {L} | {lg:.2f} | {d:+.2f} |")
big = [r for r in rows if r[0] >= 15]
xs = [r[0] for r in big]; ys = [r[3] for r in big]
mx, my = sum(xs) / len(xs), sum(ys) / len(ys)
slope = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)
ds = [r[4] for r in big]
print(f"\nn >= 15: {len(big)} rows, least-squares slope of log2 w against n = {slope:.4f} (4^n gives 2, (9/8)^n gives {math.log2(9/8):.4f})")
print(f"log2(w/4^n): mean {sum(ds)/len(ds):+.2f}, min {min(ds):+.2f}, max {max(ds):+.2f}")
print(f"random model: mean of log2 of an Exp(1) variable = {(-0.5772156649)/math.log(2):+.2f}")
print("distinct minimising seeds:", len({r[1] for r in rows}), "of", len(rows))
with open("minimal-seeds.csv", "w") as f:
    f.write("pairs,least_w,least_odd_input,pairs_survived,labels\n")
    for n, w, L, lg, d, bits in rows:
        f.write(f"{n},{w},{2*w-5},{L},{bits}\n")
