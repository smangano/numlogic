"""Does the law of the top converge under backward moves? Uniform tops of 400 bits; K-bit prefix after n = 0, 4, ..., 24 backward moves.
Total variation between consecutive checkpoints, with the noise floor (TV between two independent halves at the same step).
python3 limitlaw.py samples"""
import sys, random, collections
from multiprocessing import Pool
N = int(sys.argv[1]); CH = [0, 4, 8, 12, 16, 20, 24]; KS = (6, 8, 12)
def step(cur):
    z = len(cur) - 1
    while cur[z] == 1: z -= 1
    img = []; r = 0
    for d in range(z - 1, -1, -1):
        r = r + 1 if cur[d + 1] == 1 else 0
        img.append(cur[d] ^ (1 if r % 3 else 0))
    img.reverse(); L = 0
    while cur[L] == 1: L += 1
    return ([1] + img, -2) if L % 3 else (img[2:], 1)
def work(seed):
    rng = random.Random(seed); out = []
    for _ in range(N // 4):
        cur = [1] + [rng.getrandbits(1) for _ in range(400)]; p = []; h = 0; hs = []
        for t in range(CH[-1] + 1):
            if t in CH: p.append(int(''.join(map(str, cur[:12])), 2)); hs.append(h)
            cur, dh = step(cur); h += dh
        out.append((p, hs, len(cur)))
    return out
if __name__ == "__main__":
    with Pool(4) as p: parts = p.map(work, range(4))
    R = [x for part in parts for x in part]; A = parts[0] + parts[1]; B = parts[2] + parts[3]
    print("samples", len(R), "| shortest top left", min(x[2] for x in R))
    def law(S, i, K):
        c = collections.Counter(x[0][i] >> (12 - K) for x in S); n = len(S); return {k: v / n for k, v in c.items()}
    tv = lambda a, b: 0.5 * sum(abs(a.get(k, 0) - b.get(k, 0)) for k in set(a) | set(b))
    for K in KS:
        print(f"K {K}: TV(step a, step b) [noise floor at b]:", "  ".join(f"{CH[i]}-{CH[i+1]}: {tv(law(R, i, K), law(R, i+1, K)):.4f} [{tv(law(A, i+1, K), law(B, i+1, K)):.4f}]" for i in range(len(CH) - 1)))
    for i, n in enumerate(CH):
        l = law(R, i, 6); g = sum(v for k, v in l.items() if k in (0b111000, 0b111001, 0b111010, 0b111011, 0b111111))  # leading run 3 (or 6+)
        top = sorted(l.items(), key=lambda kv: -kv[1])[:3]
        print(f"step {n}: mean gain per move so far {sum(x[1][i] for x in R) / len(R) / max(n, 1):+.3f} | commonest 6-bit tops", [(format(k, '06b'), round(v, 3)) for k, v in top])
