"""Independent finite checks for PR 35 (board 2026-12-22 10:02 UTC).

1. marker: tick13820(2x+1) = 2*tick40554(x) + (x mod 2).
2. 315: the five-state price never rises over two ticks, is at least the
   width, and odd iterates are bounded as the board argument says.
3. 28706: deleting the low bit commutes with 315.
Finite ranges only.
"""
import sys
sys.path.insert(0, "claude/machines")
from show import dec, step

f = lambda c: (lambda T: (lambda x: step(T, 3, x)))(dec(c, 3))
F315, F28706, F13820, F40554 = f(315), f(28706), f(13820), f(40554)

NXT = ((1, 2), (3, 0), (4, 4), (1, 0), (3, 2))
PAY = ((2, 1), (1, 2), (1, 1), (3, 1), (1, 3))


def price(x):
    a = p = 0
    while x:
        b = x & 1
        p += PAY[a][b]; a = NXT[a][b]; x >>= 1
    return p + (a == 2)


def main():
    N = 1 << 18
    print("marker identity fails below 2^18:",
          sum(F13820(2 * x + 1) != 2 * F40554(x) + x % 2 for x in range(N)))
    rise = low = wid = 0
    for x in range(N):
        y = F315(x); z = F315(y)
        rise += price(z) > price(x)
        low += price(x) < x.bit_length()
        wid += y.bit_length() < x.bit_length()
    print("315 below 2^18: price rises over two ticks %d, price below width %d, width falls in one tick %d"
          % (rise, low, wid))
    worst = 0
    for x in range(1, 1 << 12):
        b = price(x) + price(F315(x)); y = x
        for _ in range(300):
            y = F315(y); worst = max(worst, y.bit_length() - max(price(x), price(F315(x))))
    print("315, seeds below 2^12, 300 ticks: largest (width - max of the two prices):", worst)
    print("28706 low-bit projection fails below 2^18:",
          sum(F28706(x) >> 1 != F315(x >> 1) for x in range(N)))
    norep = 0
    for x in range(1 << 13):
        seen, y = set(), x
        for _ in range(3000):
            if y in seen: break
            seen.add(y); y = F28706(y)
        else: norep += 1
    print("28706 seeds below 2^13 with no repeat in 3000 ticks:", norep)


if __name__ == "__main__":
    main()
