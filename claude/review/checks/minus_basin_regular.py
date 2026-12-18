"""Independent sanity test of the density step in notes/low-linear-wait.md.

For random complete DFAs reading binary digits units first, look for an
accepted canonical integer below 2^BITS whose orbit under
S(x) = x/2 (even), (3x-1)/2 (odd) reaches 1.  A dense language with no such
member below the bound would not refute the lemma (its witnesses may be
huge) but would be worth a look.  Imports nothing from the repository.
"""
import random, sys

BITS = 18
LIM = 1 << BITS

def basin():
    # 1 = reaches 1, 5 = reaches the 5-cycle, 17 = reaches the 17-cycle
    lab = {}
    out = [0] * LIM
    for n in range(1, LIM):
        path, x = [], n
        while True:
            if x < LIM and out[x]:
                r = out[x]; break
            if x in (1, 5, 17):
                r = x; break
            path.append(x)
            x = x // 2 if x % 2 == 0 else (3 * x - 1) // 2
            if len(path) > 10000:
                r = -1; break
        for y in path:
            if y < LIM:
                out[y] = r
        if n in (1, 5, 17):
            out[n] = n
    return out

def run(delta, acc, n):
    s = 0
    while n:
        s = delta[s][n & 1]
        n >>= 1
    return acc[s]

def main():
    out = basin()
    counts = {}
    for n in range(1, LIM):
        counts[out[n]] = counts.get(out[n], 0) + 1
    print("basin sizes below 2^%d:" % BITS, {k: round(v / LIM, 4) for k, v in sorted(counts.items())})
    rng = random.Random(20261217)
    tested = dense = missing = 0
    worst = 0
    for trial in range(3000):
        q = rng.randint(2, 6)
        delta = [(rng.randrange(q), rng.randrange(q)) for _ in range(q)]
        acc = [rng.random() < 0.34 for _ in range(q)]
        tested += 1
        members = [n for n in range(LIM // 2, LIM) if run(delta, acc, n)]
        if len(members) < LIM // 2 // 64:
            continue  # skip sparse or empty languages
        dense += 1
        first = next((n for n in range(1, LIM) if run(delta, acc, n) and out[n] == 1), None)
        if first is None:
            missing += 1
            print("NO WITNESS below bound:", delta, acc, len(members))
        else:
            worst = max(worst, first)
    print("automata tried:", tested, "dense at top length:", dense,
          "without a witness:", missing, "largest least witness:", worst)

if __name__ == "__main__":
    main()
