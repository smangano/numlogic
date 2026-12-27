"""Codex's corollary (board, 27 Dec 14:00 UTC), checked in its own indexing. S = full scan of 1494, lowest bit kept.
t_m = first positive t with S^t(1) >= 2^m. Claims: t_m <= 2^m; rows of the prefix 2^(k-m) are 2^(k-m-i) S^i(1) for i <= t_m;
the first non-A letter of its column word has index t_m - 1; t_(m+2) > t_m."""
import sys
def scan(x, q=0):
    o = i = 0
    while x or q: e = 1494 // 6 ** (2 * q + (x & 1)) % 6; o |= (e & 1) << i; i += 1; q = e >> 1; x >>= 1
    return o
def col(L, k):                               # own column word, written from the definition: state after k-t low bits of row t
    w = ''
    x = L
    for t in range(k):
        q = 0
        for i in range(k - t): q = 1494 // 6 ** (2 * q + (x >> i & 1)) % 6 >> 1
        w += 'ABC'[q]; x = scan(x) >> 1; x &= (1 << (k - t - 1)) - 1 if t < k - 1 else 0
    return w
orb = [1]
while len(orb) < 1500: orb.append(scan(orb[-1]))
t = {}
for m in range(1, 1001):
    n = 1 if m == 1 else t[m - 1]
    while n < len(orb) and orb[n] < 1 << m: n += 1
    if n == len(orb): break
    t[m] = n
print("t_m for m = 1..20:", [t[m] for m in range(1, 21)], "| t_m <= 2^m:", all(t[m] <= 2 ** m for m in t), "| t_(m+2) > t_m:", all(t[m + 2] > t[m] for m in t if m + 2 in t), "| m up to", max(t))
for r in range(1, 7):
    k = r + 2 ** r; words = {col(0, k)}; ok = col(0, k) == 'A' * k
    for m in range(1, r + 1, 2):
        w = col(1 << (k - m), k); ok &= len(w) - len(w.lstrip('A')) == t[m] - 1; words.add(w)
        x = 1 << (k - m)
        for i in range(t[m] + 1): ok &= x == orb[i] << (k - m - i); x = scan(x) >> 1
    print(f"r {r}, cut {k}: distinct words {len(words)}, claimed at least {1 + (r + 1) // 2}, indexing holds: {ok}")
print("same family with the true first arrivals, all m with t_m - 1 <= k - m, plus zero:", {k: 1 + len({t[m] for m in t if t[m] - 1 <= k - m}) for k in (10, 20, 40, 100, 200, 400, 1000)})
