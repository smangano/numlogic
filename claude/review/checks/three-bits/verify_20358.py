# Direct check, from the base-six code alone, of a pair of padded 31-bit inputs of 20358 that agree after n + j ticks on every
# common j-bit extension for j <= 2 and differ on a three-bit extension: two extra bits do not determine the response on 20358.
CODE = 20358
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
n, x, z = 31, 892699114, 883895563
u, v = start(x, n), start(z, n)
print(f"code {CODE}  width {n}  x = {x}  z = {z}  both below 2^n: {x < 2**n and z < 2**n}")
print("   column of x:", "".join("ABC"[q] for q in u)); print("   column of z:", "".join("ABC"[q] for q in v))
print(f"   agree through 0, 1, 2, 3 extra bits: {[agree(n, x, z, k) for k in range(4)]}")
print("   the seven answers through two bits (j, t, row):", [(j, t, run(x + (t << n), n + j)) for j in range(3) for t in range(1 << j)])
print("   splits through three bits (j, t, row from x, row from z):", [(j, t, run(x + (t << n), n + j), run(z + (t << n), n + j)) for j in range(4) for t in range(1 << j) if run(x + (t << n), n + j) != run(z + (t << n), n + j)])
