"""Merge chunk files of reentry58 over the longest complete prefix of chunks.

usage: merge58.py outdir [json_out]
Prints a compact summary; optionally writes the merged tables as JSON.
"""
import sys, os, json, math
from collections import defaultdict

d = sys.argv[1]
have = set()
for f in os.listdir(d):
    if f.startswith("chunk-") and f.endswith(".txt"):
        have.add(int(f[6:-4]))
n = 0
while n in have:
    n += 1
K = defaultdict(int); firstK = {}
TH = defaultdict(int); firstTH = {}
TD = defaultdict(int); firstTD = {}
E1 = defaultdict(int); E2 = defaultdict(int); BU = defaultdict(int)
seeds = overflow = 0; maxbits = (0, 0); maxgain = (0, 0); L = None
for c in range(n):
    for line in open(f"{d}/chunk-{c}.txt"):
        p = line.split()
        if p[0] == "C":
            L = int(p[2]); seeds += int(p[4]); overflow += int(p[6])
            maxbits = max(maxbits, (int(p[8]), -int(p[9])))
            maxgain = max(maxgain, (int(p[11]), -int(p[12])))
        elif p[0] in ("K", "TH", "TD"):
            cnt, first = {"K": (K, firstK), "TH": (TH, firstTH), "TD": (TD, firstTD)}[p[0]]
            k = int(p[1]); cnt[k] += int(p[2])
            if k not in first:
                first[k] = int(p[3])          # chunks are read in increasing order
        elif p[0] == "E1":
            E1[(int(p[1]), int(p[2]))] += int(p[3])
        elif p[0] == "E2":
            E2[(int(p[1]), int(p[2]))] += int(p[3])
        elif p[0] == "BU":
            BU[(int(p[1]), int(p[2]))] += int(p[3])
if n == 0:
    print("no complete prefix yet; chunks present:", len(have)); sys.exit()
top = n << L
print(f"complete prefix: {n} chunks of 2^{L}; all n = 3 mod 4 below {top} = 2^{math.log2(top):.3f}; chunks present in total: {len(have)}")
print(f"seeds {seeds}  overflow {overflow}  largest value {maxbits[0]} bits (seed {-maxbits[1]})  largest gain {maxgain[0]} bits (seed {-maxgain[1]})")
print("\nchain length K (successful re-entries before the visit to 5 mod 8)")
print("  K        count   count/seeds     3^-K*(2/3)   least seed   K/log2(seed)")
for k in sorted(K):
    s = firstK[k]
    print(f"  {k:2d} {K[k]:14d}  {K[k]/seeds:.6e}  {(2/3)*3.0**-k:.6e}  {s:14d}   {k/math.log2(s):.3f}")
print("\nresolution time tau: first of (visit to 5 mod 8) or (drop below the seed)")
print("  tau   by hit        least seed     by drop       least seed")
for k in sorted(set(TH) | set(TD)):
    print(f"  {k:2d} {TH.get(k,0):14d} {firstTH.get(k,0):14d} {TD.get(k,0):14d} {firstTD.get(k,0):14d}")
LOG = math.log2(3)
ev = sum(BU.values())
viol = sum(v for (b, u), v in BU.items() if (LOG - 1) * u >= (2 - LOG) * b)
print(f"\nsuccessful events {ev}; re-entry depth u' with (log2 3 - 1) u' >= (2 - log2 3) b: {viol} = {viol/ev:.4f}")
mean_u = sum(u * v for (b, u), v in BU.items()) / ev
mean_b = sum(b * v for (b, u), v in BU.items()) / ev
print(f"mean b {mean_b:.4f} (model 4/3), mean re-entry depth u' {mean_u:.4f} (model 2)")
for name, E in (("first", E1), ("later", E2)):
    tot = sum(E.values()); even = sum(v for (u, e), v in E.items() if e % 2 == 0)
    print(f"{name} events {tot}; survive (e even) {even/tot:.6f} (model 1/3)")
if len(sys.argv) > 2:
    json.dump({"chunks": n, "L": L, "seeds": seeds, "K": dict(K), "firstK": firstK, "TH": dict(TH), "firstTH": firstTH,
               "TD": dict(TD), "firstTD": firstTD,
               "E1": {f"{u},{e}": v for (u, e), v in E1.items()}, "E2": {f"{u},{e}": v for (u, e), v in E2.items()},
               "BU": {f"{b},{u}": v for (b, u), v in BU.items()}}, open(sys.argv[2], "w"))
