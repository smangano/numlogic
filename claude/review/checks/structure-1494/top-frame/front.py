"""Ordinary 1494: how fast does a change in the low part reach the top?
Tick: scan low to high with the 3-state table (state 0 copies; a copied 1 starts a block; the next bit is flipped; if that bit was 0 one
more bit is flipped), continue on zeros, drop the lowest output bit.  Width changes by +1 (G) or -2 (S) every tick.
Experiment: random n-bit x, run T0 ticks, then replace everything below (top - d) by fresh random bits and run both copies.
tau(d) = first tick at which the two move sequences (G/S) differ.  Reports quantiles of tau for each d, and the share never differing in T ticks."""
import random, sys
E = [[(0,0),(1,1)],[(2,1),(0,0)],[(0,1),(0,0)]]   # E[q][b] = (next, emit)
def tick(bits):
    q = 0; out = []
    for b in bits:
        q2, e = E[q][b]; out.append(e); q = q2
    while q:
        q2, e = E[q][0]; out.append(e); q = q2
    out = out[1:]
    while out and out[-1] == 0: out.pop()
    return out
def moves(bits, T):
    m = []
    for _ in range(T):
        nb = tick(bits); m.append(len(nb) - len(bits)); bits = nb
    return m
if __name__ == "__main__":
    random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
    n, T0, T, trials = 1500, 150, 600, 24
    for d in (4, 8, 16, 32, 64, 128):
        taus = []
        for _ in range(trials):
            x = [random.getrandbits(1) for _ in range(n-1)] + [1]
            for _ in range(T0): x = tick(x)
            y = [random.getrandbits(1) for _ in range(len(x)-d)] + x[len(x)-d:]
            a, b = moves(x, T), moves(y, T)
            taus.append(next((i+1 for i in range(T) if a[i] != b[i]), 10**9))
        taus.sort(); fin = [t for t in taus if t < 10**9]
        print(f"d {d:4d}: never differ within {T} ticks: {len(taus)-len(fin)}/{trials}; tau min {taus[0]} quartiles {taus[trials//4]} {taus[trials//2]} {taus[3*trials//4]} max finite {fin[-1] if fin else None}", flush=True)
    x = [random.getrandbits(1) for _ in range(n-1)] + [1]; m = moves(x, 900)
    print("mean width change per tick over 900 ticks of one 1500-bit input:", sum(m)/len(m), "| share of G moves:", sum(1 for v in m if v == 1)/len(m))
