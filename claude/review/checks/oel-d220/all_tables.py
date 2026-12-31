"""Run the D2.20 searches on every candidate table, and compare with my own sampled truth. No Lean.
Run from orbit-evolution-lab: python3 -B -S ../claude/review/checks/oel-d220/all_tables.py"""
import re, sys, time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
sys.path.insert(0, str(Path.cwd()))
from oel import d220search as S
OPEN = [1494, 14031, 18015, 1611, 11286, 20358, 23643, 28707, 28724]
def rows(c): return [[c // 6**i % 6 // 2, c // 6**i % 6 % 2] for i in range(6)]
def tick(T, x):
    q = 0; out = 0; n = x
    for i in range(x.bit_length() + 2):
        q, o = T[2*q + (n & 1)]; out |= o << i; n >>= 1
    return out >> 1
def score(d, k, x):
    s = 0
    while x: e = 2*k + (x & 1); s += d["pay"][e]; k = d["step"][e]; x >>= 1
    return s + d["stop"][k]
def job(c):
    T = rows(c); res = {}; t0 = time.time(); bad = 0
    for m in (1, 2, 3):
        t = time.time(); r = S.search(T, dict(kind="counter", width=m, limit=3, pick=0)); fits = r["trace"][0]["fits"]; dt = time.time() - t
        blocks = r["trace"][0]["blocks"]
        # Independent look at the same blocks, by sampling: which counters fall along the tick on the domain?
        sampled = single = 0; M = 1 << m
        groups = {}
        for b in blocks: groups.setdefault(tuple(r for r, _ in b["map"]), []).append(b)
        for dom, bs in groups.items():
            xs = [x for x in range(1 << 9) if x % M in dom]; F = {x: tick(T, x) for x in xs}
            maps = [(lambda x, b=dict(b["map"]), j=b["length"]: ((x >> m) << (m+j)) + b[x % M]) for b in bs]
            for x in xs[:64]:
                for f in maps: bad += tick(T, f(x)) != f(F[x])
            for i in range(1, 1025):
                d = S.digit_counter(i); D = lambda x: score(d, x & 1, x >> m)
                if any(D(F[x]) > D(x) for x in xs): continue
                gains = [{D(f(x)) - D(x) for x in xs[:128]} for f in maps]
                a = sum(g == {1} for g in gains); z = sum(g == {0} for g in gains)
                sampled += a * z; single += a > 0
        res[m] = (len(blocks), fits, sampled, single, dt)
    return c, res, bad, time.time() - t0
if __name__ == "__main__":
    s = Path("../lean/SmallMachineCycling.lean").read_text(); i = s.index("def candidates")
    codes = sorted(set(map(int, re.findall(r"\d+", s[i:s.index("]", i)].split("[", 1)[1]))) | set(OPEN))
    tot = [0, 0, 0, 0]; slow = 0
    with ProcessPoolExecutor(3) as ex:
        for c, r, bad, t in ex.map(job, codes):
            row = {m: v[:4] for m, v in r.items()}; slow = max(slow, max(v[4] for v in r.values()))
            for k in range(4): tot[k] += any(v[k] for v in row.values())
            if any(v[1] or v[2] or v[3] for v in row.values()) or c in OPEN: print(c, "open" if c in OPEN else "", row, "bad", bad, f"{t:.0f}s", flush=True)
    print(f"{len(codes)} tables. With a block: {tot[0]}; with a D2.20 counter fit: {tot[1]}; same by sampling: {tot[2]}; with a falling counter that charges some block 1: {tot[3]}. Slowest single search {slow:.1f}s")
    print("columns: width: (blocks, D2.20 counter fits, fits by sampling, counters charging one block)")
