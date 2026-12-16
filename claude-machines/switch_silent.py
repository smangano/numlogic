"""Uniform charge for a zero stretch and its next mark. See paper/switch-two-state.md."""
from audit_alternative import require


def run_length(m, g):
    # Count positions, including the initial one. Each transition
    # determines its own bit since m is odd.
    length = 1
    while length <= m:
        if g % 4 == 0:
            g //= 4
        elif (g + m) % 4 == 0:
            g = (g + m) // 4
        else:
            return length
        length += 1
    raise RuntimeError("Repeated unit in a zero stretch")


def upper(s):
    m = 3**s
    h = ((m+6).bit_length()+1)//2
    modulus = 4**h
    require(modulus > m+6, s)
    # Any stretch longer than h positions determines h control bits
    # and hence one candidate g modulo 4^h.
    digits = [0]
    for i in range(h):
        digits += [a + 4**i for a in digits]
    best = h
    for a in digits:
        g = (-m*a) % modulus
        if g <= m+6 and g % 3:
            best = max(best, run_length(m, g))
    return best


if __name__ == "__main__":
    for s in range(2, 22):
        limit = upper(s)
        if s <= 12:
            m = 3**s
            brute = max(run_length(m, g) for g in range(1, m+7) if g % 3)
            require(brute <= limit, (s, brute, limit))
        cost = (22-s)*(limit+1)
        require(cost <= 204, (s, cost))
        print(f"s={s:2} positions<={limit:2} charge<={cost:3}")
