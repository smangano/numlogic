# Direct check, from the base-six code alone, that a pair of padded inputs ties through two extra bits (Codex's Agree n x z 2),
# has columns that first differ as B versus A (so Codex's Shape fails), and splits on a three-bit extension.
import sys
CODE = 1494
def row(q, b): return CODE // 6 ** (2 * q + b) % 6
def nxt(q, b): return row(q, b) // 2
def out(q, b): return row(q, b) % 2
def scan(x):
    q, y, p = 0, 0, 0
    while x:
        b = x & 1; y |= out(q, b) << p; q = nxt(q, b); x >>= 1; p += 1
    y |= out(q, 0) << p; y |= out(nxt(q, 0), 0) << (p + 1)          # flush: two more cells
    return y
def tick(x): return scan(x) >> 1
def run(x, t):
    for _ in range(t): x = tick(x)
    return x
def start(x, n):                                                     # states entering column n at ticks 0..n-1
    w = []
    for t in range(n):
        q = 0
        for p in range(n - t): q = nxt(q, (x >> p) & 1)
        w.append(q); x = tick(x)
    return w
def agree(n, x, z, k): return all(run(x + (t << n), n + j) == run(z + (t << n), n + j) for j in range(k + 1) for t in range(1 << j))
def shape(u, v):                                                     # Codex's Shape (SmallMachineExtension1494.lean, line 114)
    for i, (a, b) in enumerate(zip(u, v)):
        if a != b:
            return (a == 2 and b == 0 and v[i + 1:i + 2] == [2]) or (a == 0 and b == 2 and u[i + 1:i + 2] == [2])
    return True
for n, x, z in [(16, 19450, 56826), (36, 58654196736, 4556333128), (37, 69811519708, 112274311184), (37, 4597227810, 5939363968)]:
    u, v = start(x, n), start(z, n)
    i = next(i for i in range(n) if u[i] != v[i])
    splits = [(j, t, run(x + (t << n), n + j), run(z + (t << n), n + j)) for j in range(4) for t in range(1 << j) if run(x + (t << n), n + j) != run(z + (t << n), n + j)]
    print(f"width {n}  x = {x}  z = {z}  both below 2^n: {x < 2**n and z < 2**n}")
    print("   column of x:", "".join("ABC"[q] for q in u)); print("   column of z:", "".join("ABC"[q] for q in v))
    print(f"   Agree n x z 2: {agree(n, x, z, 2)}   Agree n x z 3: {agree(n, x, z, 3)}   first difference at position {i + 1}: {'ABC'[u[i]]} versus {'ABC'[v[i]]}   Shape: {shape(u, v)}")
    print("   splits through three bits (j, t, result from x, result from z):", splits[:3])
