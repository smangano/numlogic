"""Independent checks of numerical claims in the README section "Forbidding consecutive label-1 pairs"."""
def path(w, n):
    ws, es = [w], []
    for _ in range(n):
        r = ws[-1] % 8
        if r not in (0, 7): return None
        es.append(1 if r == 7 else 0)
        ws.append((9 * ws[-1] + es[-1]) // 8)
    return ws, es

# 1. mod 17 reformulation
p = path(391, 3)
print("391 path:", p)
ws, es = p
s = [ws[i] + ws[i + 1] for i in range(3)]
print("sums:", s, "residues mod 17:", [x % 17 for x in s], "labels of sums:", [1 if x % 8 == 7 else 0 if x % 8 == 0 else None for x in s[:2]])
bad = 0; tested = 0
for w in range(3, 2_000_000):
    q = path(w, 6)
    if q is None: continue
    ws, es = q
    if any(es[i] and es[i + 1] for i in range(5)): continue      # only no-11 paths
    tested += 1
    for i in range(5):
        si, sj = ws[i] + ws[i + 1], ws[i + 1] + ws[i + 2] if i + 2 <= 6 else None
        f = es[i] + es[i + 1]
        if 8 * si != 17 * ws[i] + es[i] or si % 17 not in (0, 15) or (si % 17 == 15) != (es[i] == 1):
            bad += 1
        if i + 2 <= 6 and 8 * sj != 9 * si + f:
            bad += 1
        # recovery of w and e from the sum
        if ws[i] != (8 * si) // 17 or es[i] != (8 * si) % 17:
            bad += 1
print("no-11 paths of 6 pairs below 2,000,000:", tested, " violations of the mod-17 dictionary:", bad)

# 2. the 1927 example
ws, es = path(1927, 5)
print("1927:", ws, "labels", "".join(map(str, es)))
def least_seed(word):
    """Least positive w whose first len(word) labels equal word (residue mod 8^n)."""
    n = len(word); best = None
    lo, mod = 0, 1
    # solve digit by digit: w mod 8^k is determined by the first k labels
    cands = [0]
    for k in range(1, n + 1):
        new = []
        for c in cands:
            for d in range(8):
                x = c + d * 8 ** (k - 1)
                q = path(x + 8 ** k * 0, k) if x else None
                # test with a large lift so the prefix is determined by the residue
                t = path(x + 8 ** (k + 2), k)
                if t and t[1] == list(word[:k]):
                    new.append(x)
        cands = new
    assert len(cands) == 1, cands
    r = cands[0]
    return r if r >= 1 else 8 ** n
for wd in ([0, 0, 0, 0], [0, 1, 0, 1], [1, 0, 1, 0], [1, 1, 1, 1], [0, 1, 1, 0]):
    print("word", "".join(map(str, wd)), "least positive boundary state:", least_seed(wd))
