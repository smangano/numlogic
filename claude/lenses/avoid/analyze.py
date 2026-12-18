"""Compare an avoid.cpp census with the exact 2-adic law of the death time.

usage: analyze.py census.txt
For t >= maxLeafSteps the census is complete.  Prints, per band of t, the number
of seeds below 2^L dying at t, the number 2^L * P(death = t) expected if the
bits of n beyond the L-th played no role, and the same for the tail (death >= t).
For MB=3, F={5} it also prints the run lengths j (trailing ones of the odd
iterates at the start of each block) of the longest odd survivors.
"""
import sys, math
from check_small import law


def main():
    lines = open(sys.argv[1]).read().splitlines()
    head = lines[0].split()
    mb = int(head[1].split("=")[1]); fmask = int(head[2].split("=")[1]); L = int(head[3].split("=")[1])
    maxleaf = int(lines[1].split("maxLeafSteps=")[1])
    print(lines[0]); print(lines[1])
    H = {int(l.split()[1]): int(l.split()[2]) for l in lines if l.startswith("H ")}
    minseed = {int(l.split()[1]): int(l.split()[3]) for l in lines if l.startswith("H ")}
    tmax = max(H)
    lw = law(mb, fmask, tmax + 400)
    X = 1 << L
    tail_law = [0.0] * (len(lw) + 1)
    for t in range(len(lw) - 1, -1, -1):
        tail_law[t] = tail_law[t + 1] + float(lw[t])
    rate = float(lw[200] / lw[199])
    print(f"decay of the law per step: {rate:.6f}  (2^{math.log2(rate):.5f}); complete for t >= {maxleaf}")
    print("t_from  seeds_dying_at>=t  expected  ratio   least_seed_surviving_to_t")
    obs_tail, least = 0, None
    rows = []
    for t in range(tmax, maxleaf - 1, -1):
        obs_tail += H.get(t, 0)
        if t in minseed:
            least = minseed[t] if least is None else min(least, minseed[t])
        rows.append((t, obs_tail, X * tail_law[t], least))
    step = max(1, (tmax - maxleaf) // 40)
    for t, o, e, m in reversed(rows):
        if (t - maxleaf) % step == 0 or t == tmax:
            print(f"{t:5d} {o:14d} {e:14.2f} {o / e if e else float('nan'):7.3f}   {m}")
    print(f"expected number surviving beyond the last observed death (t > {tmax}): {X * tail_law[tmax + 1]:.3f}")
    if mb == 3 and fmask == 32:
        print("run lengths j per block (A^(j-1)B, growth 3^j / 2^(j+1)) of the longest odd survivors:")
        seen = 0
        for l in lines:
            if not l.startswith("R "):
                continue
            t, seed = int(l.split()[1]), int(l.split()[2])
            if seed % 2 == 0 or t < 0:
                continue
            y, js = seed, []
            while y % 8 != 5 and y != 1 and len(js) < 400:
                j = ((y + 1) & -(y + 1)).bit_length() - 1
                js.append(j)
                y = (3 ** j * ((y + 1) >> j) - 1) // 2
                if y % 2 == 0:         # the run ended on 5 mod 8: the orbit left the class
                    break
            print(f"  seed {seed} (t={t}): {len(js)} blocks, mean j {sum(js) / len(js):.3f}, j's: {''.join(str(min(j, 9)) for j in js)}")
            seen += 1
            if seen == 6:
                break


if __name__ == "__main__":
    main()
