"""Cost of staying on a periodic move word for a uniformly random, infinitely wide row of 1494.

Exact chain of the top: the known top H gains, at every tick, the run of l ones that the scan writes just below it and
the zero under that run; l is geometric (P(l) = 2^-(l+1)), independent of everything known, and the scan arrives at the
bottom of H in state l mod 3.  Multilevel splitting: particles that leave the word are dropped, the rest are resampled.

    python3 -B qcost.py WORD PERIODS PARTICLES [SEED]
    python3 -B qcost.py test
"""
import sys, random, math

# byte table of the scan: TAB[q][byte] = (output byte, next state)
TAB = [[None] * 256 for _ in range(3)]
for q0 in range(3):
    for b in range(256):
        q, o = q0, 0
        for i in range(8):
            x = (b >> i) & 1
            y = x if q == 0 else 1 - x
            o |= y << i
            q = 0 if y == 0 else (q + 1) % 3
        TAB[q0][b] = (o, q)

def scan(H, q):
    n = (H.bit_length() + 10) // 8 + 1          # at least two zero bits above the top
    out = bytearray(n)
    tab = TAB
    for i, b in enumerate(H.to_bytes(n, "little")):
        o, q = tab[q][b]
        out[i] = o
    return int.from_bytes(out, "little")

def tick(H, rnd):
    l = 0
    while rnd.getrandbits(1):
        l += 1
    Y = scan(H, l % 3)
    move = "G" if Y.bit_length() > H.bit_length() else "S"
    return (Y << (l + 1)) | (((1 << l) - 1) << 1), move

def selftest():
    """The chain against known exact values: P(G) = 4/7 at the first tick, 13/21 at the second, and the 8-tick
    figure of topsum (share of rows never below their start during 8 ticks: 0.1936)."""
    rnd = random.Random(11)
    N = 200000
    g1 = g2 = stay = 0
    for _ in range(N):
        H, h, low = 1, 0, 0
        for t in range(8):
            H, mv = tick(H, rnd)
            h += 1 if mv == "G" else -2
            low = min(low, h)
            if t == 0 and mv == "G": g1 += 1
            if t == 1 and mv == "G": g2 += 1
        if low >= 0: stay += 1
    print(f"P(G at tick 1) = {g1/N:.4f} (exact 4/7 = 0.5714);  P(G at tick 2) = {g2/N:.4f} (exact 13/21 = 0.6190);  "
          f"never below start in 8 ticks: {stay/N:.4f} (exact 0.1936)")


if __name__ == "__main__":
    if sys.argv[1] == "test":
        selftest(); sys.exit(0)
    word, periods, N = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    rnd = random.Random(int(sys.argv[4]) if len(sys.argv) > 4 else 1)
    parts = [1] * N
    logp = 0.0
    P = len(word)
    per_period = []
    for j in range(periods):
        start = logp
        for k in range(P):
            want = word[k]
            nxt = []
            for H in parts:
                H2, mv = tick(H, rnd)
                if mv == want:
                    nxt.append(H2)
            if not nxt:
                print(f"all particles lost at tick {j * P + k + 1} (they shared one top; use more particles)"); sys.exit(0)
            logp += math.log2(len(nxt) / len(parts))
            parts = nxt
            if len(parts) < N:
                parts = [rnd.choice(parts) for _ in range(N)]
        per_period.append(start - logp)
        gain = sum(1 if m == "G" else -2 for m in word)
        print(f"period {j+1:3d}: cost {per_period[-1]:6.3f} bits; total {-logp:8.2f} bits", flush=True)
