# Direct check, from the base-six code alone, that four pairs of padded inputs tie through two extra bits (Codex's Agree n x z 2)
# while their columns share an ending that contains marks and finishes with B.  That is obstruction (1) of
# notes/1494-endings.md (PR 83): Codex's QuietEnd and EndCheck fail on these complete columns.  Three bits still split each pair.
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
def quiet_end(u, v):                                                 # Codex's QuietEnd: after a disagreement a shared suffix is all As
    j = max(i for i in range(len(u)) if u[i] != v[i])
    return all(a == 0 for a in u[j + 1:])
def end_check(u, v):                                                 # Codex's EndCheck (SmallMachineExtension1494Endings.lean, lines 33-37)
    for k in range(len(u) + 1):                                      # every split u = p ++ s, v = q ++ s with p != q
        p, q, s = u[:k], v[:k], u[k:]
        if v[k:] != s or p == q: continue
        if s and s[-1] == 1: return False
        if p and q and {p[-1], q[-1]} == {1, 2} and (s[:1] == [1] or s[:2] == [0, 2]): return False
    return True
for n, x, z in [(45, 11158733979778, 13294567981384), (45, 4779031932962, 7759129216220), (46, 26422655844748, 26423193010304), (47, 44633336363024, 4479667800364)]:
    u, v = start(x, n), start(z, n)
    j = max(i for i in range(n) if u[i] != v[i])
    splits = [(k, t, run(x + (t << n), n + k), run(z + (t << n), n + k)) for k in range(4) for t in range(1 << k) if run(x + (t << n), n + k) != run(z + (t << n), n + k)]
    print(f"width {n}  x = {x}  z = {z}  both below 2^n: {x < 2**n and z < 2**n}")
    print("   column of x:", "".join("ABC"[q] for q in u)); print("   column of z:", "".join("ABC"[q] for q in v))
    print(f"   Agree n x z 2: {agree(n, x, z, 2)}   Agree n x z 3: {agree(n, x, z, 3)}   last difference at position {j + 1}: {'ABC'[u[j]]} versus {'ABC'[v[j]]}"
          f"   common ending: {''.join('ABC'[q] for q in u[j + 1:])}   QuietEnd: {quiet_end(u, v)}   EndCheck: {end_check(u, v)}")
    print("   first split through three bits (j, t, result from x, result from z):", splits[:1])
