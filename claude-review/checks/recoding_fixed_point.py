"""Fixed-point shortcut for part of the multiplier classification
(Claude, bad-cop reply of 2026-12-16 on output/pdf/finite-state-conjugacy.pdf).

Source T_a (constant 1, a >= 3) has the odd fixed point x0 = -1/(a-2) with
parity word 111...  After its first n bits the residual table of a translator H is
    parity reversed :  s_n(u) = H(x0 + a^n u)
    parity preserved:  s_n(u) = (H(x0 + a^n u) - y0) / b^n ,  y0 = -1/(b-2).
The script checks these formulas and counts distinct s_n, n = 0..nmax, compared
on the low `h` unread bits.      python3 -B claude-review/checks/recoding_fixed_point.py
"""


def step(x, a):
    return (a*x+1)//2 if x & 1 else x//2


def code(n, a):
    out = []
    for x in range(1 << n):
        y, w = x, 0
        for i in range(n):
            w |= (y & 1) << i
            y = step(y, a)
        out.append(w)
    return out


def run(a, b, flip, N=18, nmax=8):
    M = (1 << N)-1
    qa, qb = code(N, a), code(N, b)
    inv = [0]*(1 << N)
    for x, w in enumerate(qb):
        inv[w] = x
    H = [inv[w ^ (M if flip else 0)] for w in qa]
    x0 = (-pow(a-2, -1, 1 << N)) & M
    y0 = 0 if flip else (-pow(b-2, -1, 1 << N)) & M
    h = N-nmax
    hm = (1 << h)-1
    rows = []
    for n in range(nmax+1):
        p = x0 & ((1 << n)-1)
        row = tuple((H[(p + (u << n)) & M] >> n) & hm for u in range(1 << h))
        # formula check: H(x0 + 2^n u') = y0 + 2^n s_n, valid modulo 2^(N-n)
        prec = (1 << (N-2*n))-1
        for u in range(0, 1 << h, 5):
            uu = (u - (x0 >> n)) & M          # so that p + 2^n u = x0 + 2^n uu
            w = H[(x0 + pow(a, n, 1 << N)*uu) & M]
            if not flip:
                w = (w - y0) * pow(b, -n, 1 << N)
            full = (H[(p + (u << n)) & M] - (y0 & ((1 << n)-1))) >> n
            if not flip:
                full -= y0 >> n
            assert (w - full) & prec == 0
        rows.append(row)
    return len(set(rows)), nmax+1


def v2(x):
    return (x & -x).bit_length()-1


def main():
    print("pair  orientation  distinct tables along the fixed point / prefixes tried"
          "   v2(a^j-1) vs v2(b^j-1), j=1,2")
    for a, b in [(3, 9), (3, 5), (3, 7), (5, 7), (5, 9), (3, 3)]:
        for flip in (False, True):
            d, t = run(a, b, flip)
            print(f"{a}->{b}  {'reversed ' if flip else 'preserved'}    {d}/{t}"
                  f"        {[(v2(a**j-1), v2(b**j-1)) for j in (1, 2)]}")


if __name__ == "__main__":
    main()
