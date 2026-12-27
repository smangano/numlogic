"""Independent check of the period-45 cycle point reported by the lap-45 census (parity word 19f5dd6219c3, 140 rows). Standard library only."""
def S(x):
    out = i = q = 0
    while x or q:
        d = 1494 // 6 ** (2 * q + x % 2) % 6; q, b = divmod(d, 2); out |= b << i; x >>= 1; i += 1
    return out
F = lambda x: S(x) >> 1
P = 45; word = 0x19f5dd6219c3
def solve(par, N):
    # least x mod 2^N whose parity at tick t is par(t), t < N: the parity map is a prefix bijection
    x = 0
    for i in range(N):
        y = x
        for _ in range(i): y = F(y)
        if (y & 1) != par(i): x |= 1 << i
    return x
for name, par in (("tick 0 = lowest bit", lambda t: word >> (t % P) & 1), ("tick 0 = highest bit", lambda t: word >> (P - 1 - t % P) & 1)):
    x = solve(par, 260)
    y = x; orbit = [x]
    for _ in range(P): y = F(y); orbit.append(y)
    per = next((p for p in range(1, P + 1) if orbit[p] == x), None)
    print(name, "| x has", x.bit_length(), "bits | F^45(x) == x:", y == x, "| least period:", per, "| widths on the orbit", min(v.bit_length() for v in orbit), "to", max(v.bit_length() for v in orbit))
    if y == x: print("  least point of the cycle:", hex(min(orbit[:P])))
