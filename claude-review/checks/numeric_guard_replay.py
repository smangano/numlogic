"""Independent replay of the smaller example in paper/low-linear-wait.md, section 7.

Seed x = (2^769 + 3) * 2^4096 - 2 under T (halve, or (3y+1)/2).  Re-derives
the window of section 4 from the prose and imports nothing from the repository.
Also reports how far the bound is from (log2 3) n at this width.
"""
from math import log2

V, L = 4096, 768
ell = L + 2
H = (1 << (L + 1)) + 3
x = H * (1 << V) - 2
m = x.bit_length()
assert m == V + ell
R = int(log2(3) * V) - 2 * L
MARK = "101110"          # u 1^2 u with u = 01 read units first, written high first

y, odd, drops, misses = x, 0, [], []
for t in range(1, R + 1):
    if y & 1:
        y = (3 * y + 1) // 2
        odd += 1
    else:
        y //= 2
    if y < x:
        drops.append(t)
    # A = 3^(odd count) / 2^(t - V) relative to H, as in section 4
    f = (3 ** odd).bit_length() - 1 + (V - t) + ell + 2     # floor(log2 A) + ell + 2
    b = min(ell, f - m)
    if b < 5:
        misses.append(t)
        continue
    g = f - b
    assert g >= m and y < (1 << f)
    window = format(y >> g, "b")
    if MARK not in window:
        misses.append(t)

z = x
for _ in range(2):
    z = (3 * z + 1) // 2 if z & 1 else z // 2
n = z.bit_length()
print("width of x:", m, " horizon R:", R)
print("ticks below x:", drops)
print("last tick whose window lacks the marker:", max(misses) if misses else None)
print("width of z:", n, " wait:", R - 2, " (log2 3) n:", round(log2(3) * n),
      " wait/n:", round((R - 2) / n, 3))
