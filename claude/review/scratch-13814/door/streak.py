"""Machine 13814: the longest possible climbing streak, by linear algebra over GF(2).

Below the barrier every frozen-type cell holds 1 and the scanner acts on the free-type cells as a running XOR:
a free cell holding z (z = 1 - bit) read in state s (A = 0, B = 1) becomes 1 + s, and the state becomes s + z.
"B arrives at the barrier" is the condition s = 1 after the last free cell.  With the free cells as unknowns, a
streak of L consecutive B ticks is a system of L affine equations; the longest streak for a barrier at height b
is the largest L for which the system has a solution.  Each B tick appends a frozen 1 and a free cell holding
z_new (0 at a wall whose next cell is 1, 1 at the top end).

Run:  python3 streak.py [max_height]     (default 300)
"""
import sys
Q = (0, 1, 0, 1, 1, 1)

def longest(i, b, znew):
    m = (b + 1) // 2 if i % 2 == 0 else b // 2
    z = [1 << (k + 1) for k in range(m)]          # bit 0 is the constant term, bit k+1 the k-th unknown
    basis = {}
    def add(eq):                                  # impose eq == 0; False if inconsistent
        while eq:
            p = eq.bit_length() - 1
            if p == 0: return False
            if p in basis: eq ^= basis[p]
            else:
                basis[p] = eq; return True
        return True
    L = 0
    while True:
        if i % 2 == 0:                            # bottom cell is free-type, read in q_i, its output is dropped
            s = Q[i] ^ z[0]; new = []
            for k in range(1, len(z)):
                new.append(1 ^ s); s ^= z[k]
        else:                                     # bottom cell is a frozen 1, read in B
            s = 1; new = []
            for k in range(len(z)):
                new.append(1 ^ s); s ^= z[k]
        if not add(s ^ 1): return L
        z = new + [znew]; i = (i + 1) % 6; L += 1
        if L > 4 * b + 100: return None

def brute(i, b, znew):
    """Same quantity by trying every content (small b only), on real tapes."""
    sys.path.insert(0, __file__.rsplit("/", 1)[0])
    from door import look, tick
    free = [j for j in range(b) if (i + j) % 2 == 0]; best = 0
    for mask in range(1 << len(free)):
        u = sum(1 << j for j in range(b) if (i + j) % 2 == 1)
        for k, j in enumerate(free):
            if not (mask >> k) & 1: u |= 1 << j            # z = 0 means the cell holds 1
        if znew == 0: u |= 0b1111111111111111 << (b + 1) if False else sum(1 << (b + 1 + 2 * k) for k in range(40))
        ii, uu, L = i, u, 0
        while True:
            r = look(ii, uu)
            if r['kind'] != ('Bw' if znew == 0 else 'Bt'): break
            L += 1; ii, uu = tick(ii, uu)
        best = max(best, L)
    return best

if __name__ == "__main__":
    top = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    for znew, name in ((0, "wall, next cell 1"), (1, "top end")):
        worst = -99; arg = None; table = {}
        for i in range(6):
            for b in range(0, top + 1):
                if (i + b) % 2 == 0: continue
                L = longest(i, b, znew); assert L is not None, (i, b)
                table[(i, b)] = L
                if L - b > worst: worst, arg = L - b, (i, b, L)
        print(f"{name}: barrier heights up to {top}, all six phases: longest streak minus height is at most {worst} (phase, height, streak = {arg})")
        print("   longest streak by height (max over phases), heights 1..24:", [max(table.get((i, b), 0) for i in range(6)) for b in range(1, 25)])
        print("   heights 100, 200, 300:", [max(table.get((i, b), 0) for i in range(6)) for b in (100, 200, 300) if b <= top])
    # cross-check the linear model against real tapes for small heights
    ok = True
    for znew in (0, 1):
        for i in range(6):
            for b in range(1, 15):
                if (i + b) % 2 == 0: continue
                ok &= brute(i, b, znew) == longest(i, b, znew)
    print("linear model equals brute force on real tapes for heights 1..14:", ok)
