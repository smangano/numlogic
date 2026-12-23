"""Numerical tests of the steps of the defect-free argument for 13814."""
import random, sys
from srs import F, Q, V, W, LONG, word
from lodd import encode, decode

def crystal(i, k):
    """Lowest k cells (as an integer) of the all-W tape at phase i: W_i, W_{i+3}, W_i, ..."""
    x = 0; j = i; pos = 0
    while pos < k:
        x |= W[j] << pos; pos += 5; j = (j + 3) % 6
    return x & ((1 << k) - 1)

random.seed(3)
# Lemma B: from ANY defect-free remainder, after t ticks (no parsing) the lowest t cells are the W crystal.
bad = 0; n = 0; mins = []
for _ in range(3000):
    i = random.randrange(6); J = random.randrange(30, 120)
    z = [random.randrange(2) for _ in range(J)]; top = random.choice('eo')
    u = decode(i, z, top)
    for t in range(1, 2 * J):
        u = F(u ^ Q[i]); i = (i + 1) % 6
        k = min(t, u.bit_length() - 3)
        if k <= 0: break
        n += 1
        if (u & ((1 << k) - 1)) != crystal(i, k): bad += 1
print(f"Lemma B: lowest t cells equal the W crystal after t ticks: {n} checks, {bad} failures")

# crystal is consistent: the all-W tape maps to the all-W tape of the next phase (below the top)
bad = 0
for i in range(6):
    for k in range(20, 90):
        u = crystal(i, k) | (1 << k)
        v = F(u ^ Q[i])
        kk = k - 3
        if (v & ((1 << kk) - 1)) != crystal((i + 1) % 6, kk): bad += 1
print("crystal maps to crystal:", "ok" if bad == 0 else f"{bad} failures")
for i in range(6): print("  phase", i, "crystal low cells:", word(crystal(i, 30) | (1 << 30))[:30])
