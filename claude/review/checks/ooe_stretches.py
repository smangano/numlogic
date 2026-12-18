"""Checks for Codex's odd-odd-even stretch question (board, 2026-12-18 03:34).

1. Block identity: if x follows odd, odd, even under the shortcut map then
   F(x) + 5 = 9 (x + 5) / 8.
2. 8^r - 5 follows r blocks and reaches 9^r - 5; the negative cycle -5 -> -7 -> -10 -> -5
   is the 2-adic point being shadowed (x follows r blocks iff 8^r divides x + 5).
3. What happens after a forced stretch: longest later stretch and odd fraction
   on the orbit of 9^r - 5 until it reaches 1.
Imports nothing from the repository.
"""


def T(v):
    return (3 * v + 1) // 2 if v % 2 else v // 2


def main():
    ok = 0
    for x in range(1, 200000, 2):
        b = T(x)
        if b % 2 == 0:
            continue
        c = T(b)
        if c % 2:
            continue
        assert 8 * (T(c) + 5) == 9 * (x + 5)
        ok += 1
    print("1. identity holds on all %d seeds below 200000 that start odd, odd, even" % ok)
    for r in range(1, 8):
        y = 8 ** r - 5
        for _ in range(3 * r):
            y = T(y)
        assert y == 9 ** r - 5
    print("2. 8^r - 5 reaches 9^r - 5 in 3r ticks for r = 1..7; T(-5), T(-7), T(-10) =", T(-5), T(-7), T(-10))
    print("3. after the forced stretch, on the orbit of 9^r - 5 until 1:")
    for r in (5, 10, 20, 40, 80, 160):
        y, K, q, best = 9 ** r - 5, 0, 0, 0
        while y != 1 and K < 100000:
            v = ((y + 5) & -(y + 5)).bit_length() - 1
            best = max(best, v // 3)
            q += y & 1
            K += 1
            y = T(y)
        print("   r=%3d: %5d ticks, longest later stretch %d blocks, odd fraction %.3f" % (r, K, best, q / K))


if __name__ == "__main__":
    main()
