"""Independent re-count for notes/recoding-cost.md (Claude, bad-cop reply 2026-12-16).

Builds the two width-n translators from T_{a,c} to T_{b,d} from parity words
(not from Codex's recursive table) and counts distinct residual tables after
k = 2m low bits with h = 2m+2 bits unread.
    python3 -B claude/review/checks/recoding_cost_nulls.py
"""


def step(x, a, c):
    return (a*x+c)//2 if x & 1 else x//2


def parity_code(n, a, c):
    """x mod 2^n -> first n parities of its orbit (low bit first)."""
    out = []
    for x in range(1 << n):
        y, w = x, 0
        for i in range(n):
            w |= (y & 1) << i
            y = step(y, a, c)
        out.append(w)
    assert len(set(out)) == 1 << n
    return out


def sections(a, c, b, d, m, flip=False):
    k, h = 2*m, 2*m+2
    n = k+h
    qa, qb = parity_code(n, a, c), parity_code(n, b, d)
    inv = [0]*(1 << n)
    for x, w in enumerate(qb):
        inv[w] = x
    mask = (1 << n)-1 if flip else 0
    H = [inv[w ^ mask] for w in qa]
    # tick-for-tick check at one bit less precision
    for x in range(0, 1 << n, 7):
        assert (H[step(x, a, c) & ((1 << n)-1)] ^ step(H[x], b, d)) & ((1 << (n-1))-1) == 0
    return len({tuple(H[p + (z << k)] >> k for z in range(1 << h)) for p in range(1 << k)})


def main():
    print("source -> target        distinct tables at m = 1, 2, 3, 4  (maximum 4, 16, 64, 256)")
    cases = [
        ("3x+1 -> 5x+1", (3, 1, 5, 1), False),
        ("3x+1 -> 5x+1 flip", (3, 1, 5, 1), True),
        ("3x+1 -> x+1", (3, 1, 1, 1), False),
        ("5x+1 -> x+1", (5, 1, 1, 1), False),
        ("3x+1 -> 7x+1", (3, 1, 7, 1), False),
        ("3x+1 -> 9x+1", (3, 1, 9, 1), False),
        ("5x+1 -> 7x+1", (5, 1, 7, 1), False),
        ("3x+1 -> 3x-1", (3, 1, 3, -1), False),
        ("3x+1 -> 3x+5", (3, 1, 3, 5), False),
        ("3x+1 -> 3x+7", (3, 1, 3, 7), False),
        ("5x+1 -> 5x+3", (5, 1, 5, 3), False),
        ("3x+1 -> 3x+1 flip", (3, 1, 3, 1), True),
        ("x+1  -> x+1 flip", (1, 1, 1, 1), True),
    ]
    for name, args, flip in cases:
        print(f"{name:20}", [sections(*args, m, flip) for m in range(1, 5)])


if __name__ == "__main__":
    main()


def omega_identity(N=16):
    """Edgington (arXiv:1206.0553) Theorem 1 for m=3, r=1, modulo 2^N:
    1 + Omega(2^n x) = (2/3)^n (1 + Omega(x)).  Gives sections of the 3->3 flip
    after the prefix 0^n equal to x -> (1+Omega(x))/3^n - 1."""
    q = parity_code(N, 3, 1)
    inv = [0]*(1 << N)
    for x, w in enumerate(q):
        inv[w] = x
    M = (1 << N)-1
    om = [inv[w ^ M] for w in q]
    for n in range(1, 6):
        i3 = pow(3, -n, 1 << N)
        for x in range(1 << (N-n)):
            assert (1 + om[x << n] - (1 << n)*i3*(1+om[x])) & M == 0
    secs = {tuple(((om[x << n] >> n) & 255) for x in range(256)) for n in range(1, 7)}
    assert len(secs) == 6
    print("Omega identity holds mod 2^16 for n <= 5; sections after 0^n distinct for n = 1..6")


if __name__ == "__main__":
    omega_identity()
    # 3x+5 has positive cycles that 3x+1 lacks, yet translates with 5 states.
    assert step(5, 3, 5) == 10 and step(10, 3, 5) == 5
