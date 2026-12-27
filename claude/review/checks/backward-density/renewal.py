"""Split the top into (L, body): L = leading run of ones, body = the 8 bits after the first zero. Uniform 400-bit tops, backward moves.
Reports the law of L by step, and TV of the law of body given L between steps, with a noise floor from two independent halves.
python3 renewal.py samples"""
import sys, random, collections
from multiprocessing import Pool
N = int(sys.argv[1]); CH = [8, 16, 24, 32, 40]; KB = 8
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
        cur = [1] + [rng.getrandbits(1) for _ in range(400)]; p = []
        for t in range(CH[-1] + 1):
            if t in CH:
                L = 0
                while cur[L] == 1: L += 1
                p.append((L, int(''.join(map(str, cur[L + 1:L + 1 + KB])), 2)))
            cur, _ = step(cur)
        out.append(p)
    return out
if __name__ == "__main__":
    with Pool(4) as p: parts = p.map(work, range(4))
    R = [x for part in parts for x in part]; A = parts[0] + parts[1]; B = parts[2] + parts[3]
    tv = lambda a, b: 0.5 * sum(abs(a.get(k, 0) - b.get(k, 0)) for k in set(a) | set(b))
    def lawL(S, i):
        c = collections.Counter(min(x[i][0], 13) for x in S); return {k: v / len(S) for k, v in c.items()}
    def lawB(S, i, cls):
        c = collections.Counter(x[i][1] for x in S if cls(x[i][0])); n = sum(c.values()); return {k: v / n for k, v in c.items()}, n
    for i, n in enumerate(CH):
        l = lawL(R, i); print(f"step {n}: P(L = 1..8) " + " ".join(f"{l.get(k, 0):.3f}" for k in range(1, 9)) + f" | P(L >= 9) {sum(v for k, v in l.items() if k >= 9):.3f} | mean L {sum(x[i][0] for x in R) / len(R):.2f}")
    print("TV of the law of L between steps:", "  ".join(f"{CH[i]}-{CH[i+1]}: {tv(lawL(R, i), lawL(R, i+1)):.4f} [noise {tv(lawL(A, i+1), lawL(B, i+1)):.4f}]" for i in range(len(CH) - 1)))
    for name, cls in (("L = 1", lambda L: L == 1), ("L = 2", lambda L: L == 2), ("L = 3", lambda L: L == 3), ("L in 4..6", lambda L: 4 <= L <= 6), ("L >= 7", lambda L: L >= 7), ("all L", lambda L: True)):
        print(f"body given {name}:", "  ".join(f"{CH[i]}-{CH[i+1]}: {tv(lawB(R, i, cls)[0], lawB(R, i+1, cls)[0]):.4f} [noise {tv(lawB(A, i+1, cls)[0], lawB(B, i+1, cls)[0]):.4f}, n {lawB(R, i+1, cls)[1]}]" for i in range(len(CH) - 1)), flush=True)
