"""Column words of 1494.  sigma_c = the states that arrive at column c during its life (from first touch to the wall).
Dual rule: non-A symbols alternate opener/closer; opener B -> C, opener C -> A, closer -> A; A's after an opener -> B's;
then append A and strip leading A's."""
import sys

def dual_step(sig):
    out = []
    par = 0
    for s in sig:
        if s == 'A':
            out.append('B' if par else 'A')
        else:
            out.append('C' if (s == 'B' and par == 0) else 'A')
            par ^= 1
    out.append('A')
    i = 0
    while i < len(out) and out[i] == 'A':
        i += 1
    return ''.join(out[i:]), i          # word, number of leading A's stripped (delta)

def column_words(x, ncols):
    """Direct simulation in fixed columns; returns for each column c the full arrival word u_c (ticks 0..c)."""
    n = x.bit_length()
    X = [(x >> c) & 1 for c in range(ncols)]            # contents at the current tick
    U = [[] for _ in range(ncols)]
    for t in range(ncols):
        q = 0
        for c in range(t, ncols):
            U[c].append("ABC"[q])
            b = X[c]
            o = b if q == 0 else 1 - b
            X[c] = o
            q = 0 if o == 0 else (q + 1) % 3
    return U

if __name__ == "__main__":
    x = int(sys.argv[1], 16); ncols = int(sys.argv[2])
    n = x.bit_length()
    U = column_words(x, ncols)
    # check the dual rule on columns >= n
    bad = 0
    for c in range(n, ncols - 1):
        full = ''.join(U[c])
        sig = full.lstrip('A')
        nxt, d = dual_step(sig) if sig else ('', 0)
        want = ''.join(U[c + 1]).lstrip('A')
        if sig and nxt != want:
            bad += 1
    print("dual rule mismatches on zero columns:", bad)
    for c in range(n, ncols, int(sys.argv[3]) if len(sys.argv) > 3 else 1):
        full = ''.join(U[c])
        sig = full.lstrip('A')
        print(f"{c:4d} born {len(full) - len(sig):4d} life {len(sig):3d}  {sig}")
