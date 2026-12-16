"""Arithmetic behind the claim that shortcut Collatz has no synchronous,
transitive, well-founded ranking (Claude, bad-cop reply of 2026-12-16).

Property P_q(u): some later point y of the orbit of u is at least q+1 bits wider
than u and has its top q+1 bits equal to one.  A q-state comparator that accepts
(u, y) reads q+1 columns (padding, 1) at the top, so it must also accept (u, y_M),
where y_M is y with M = g*r extra ones inserted there, for some 1 <= g <= q+1 and
every r >= 0.  Writing a for the column where the top run starts,
        y_M = 2^(a+M) * H - c,   H = floor(y / 2^a) + 1,   c = 2^a - (y mod 2^a),
and for tau <= a+M
        T^tau(y_M) = 3^sigma * 2^(a+M-tau) * H + T^tau(-c),
with sigma the number of odd steps of the orbit of -c.

For each q, for several rounds, and for EVERY loop length g, the script finds tau
from the orbit of -c alone, takes the least admissible M, and checks that the
orbit point T^tau(y_M) is at least q+1 bits wider than y_M with top q+1 bits one.
So y_M has the property again.  The formula is compared with direct iteration
whenever that is cheap.  The pumping step itself is standard and is not simulated.
    python3 -B claude-review/checks/collatz_no_sync_rank.py
"""


def T(x):
    return (3*x+1)//2 if x & 1 else x//2      # floor division is exact here, also for x < 0


def top_ones(y, q):
    w = y.bit_length()
    return w > q and (y >> (w-q-1)) == (1 << (q+1))-1


def first_witness(u, q):
    w, y, t = u.bit_length(), u, 0
    while True:
        y, t = T(y), t+1
        assert y > 1
        if y.bit_length() >= w+q+1 and top_ones(y, q):
            return t, y


def next_level(y, q, g):
    """Return (M, tau, y_M, Q) with Q = T^tau(y_M) a witness for y_M."""
    w = y.bit_length()
    a = w-q-1
    H, c = (y >> a)+1, (1 << a)-(y & ((1 << a)-1))
    x, sigma, tau, p3 = -c, 0, 0, 1
    while True:
        if x & 1:
            sigma, p3 = sigma+1, p3*3
        x, tau = T(x), tau+1
        V = p3*H
        L = V.bit_length()
        if L < q+3 or (V >> (L-q-3)) != (1 << (q+3))-1:   # V in [2^L (1 - 2^-(q+3)), 2^L)
            continue
        M = max(tau-a+q+3, q+3, 0)
        M += (-M) % g
        yM = (H << (a+M)) - c
        Q = (V << (a+M-tau)) + x
        if Q.bit_length() >= yM.bit_length()+q+1 and top_ones(Q, q):
            return M, tau, yM, Q


def main():
    for q, rounds in ((2, 3), (3, 3), (4, 2)):
        t, y = first_witness((1 << 40)-1, q)
        print(f"q={q}: 2^40-1 has the property (orbit point after {t} ticks, width {y.bit_length()})")
        for level in range(1, rounds+1):
            keep = None
            for g in range(1, q+2):
                M, tau, yM, Q = next_level(y, q, g)
                assert yM > y and (yM & ((1 << (y.bit_length()-q-1))-1)) == \
                       (y & ((1 << (y.bit_length()-q-1))-1))
                if tau * yM.bit_length() < 3e8:       # direct iteration when cheap
                    z = yM
                    for _ in range(tau):
                        z = T(z)
                    assert z == Q
                if g == q+1:
                    keep = (M, tau, yM, Q)
            M, tau, yM, Q = keep
            print(f"   round {level}: for every loop length 1..{q+1} a pumped word has the property again "
                  f"(g={q+1}: {M} extra ones, width {yM.bit_length()}, witness after {tau} ticks, "
                  f"{Q.bit_length()-yM.bit_length()} bits wider)")
            y = Q
    print("all checks passed")


if __name__ == "__main__":
    main()
