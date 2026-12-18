"""Exact worst-case time to lose a wire.

tau_F(N) = max over inputs x of width N of the first t >= 1 with
width(F^t(x)) < N.  Inputs that never lose a wire within CAP ticks are
listed separately (they are cycle minima in every case printed).

usage: python3 -B descent_time.py [NMAX]
"""
import sys
from machines import MACHINES, selftest

CAP = 20000

def first_descent(F, x):
    n = x.bit_length()
    lim = 1 << (n - 1)
    seen_t = 0
    y = x
    while seen_t < CAP:
        y = F(y); seen_t += 1
        if y < lim:
            return seen_t
        if y == x:
            return None
    return None

def main():
    selftest()
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 16
    for name in ("G", "U", "H2", "H4", "CF", "T"):
        F = MACHINES[name]
        print(f"## {name}")
        print("N  tau  worst_input  mean_time  never")
        for n in range(2, nmax + 1):
            worst, arg, tot, cnt, never = 0, 0, 0, 0, []
            for x in range(1 << (n - 1), 1 << n):
                t = first_descent(F, x)
                if t is None:
                    never.append(x); continue
                tot += t; cnt += 1
                if t > worst: worst, arg = t, x
            print(n, worst, arg, f"{tot/max(cnt,1):.2f}", never[:6], flush=True)

if __name__ == "__main__":
    main()
