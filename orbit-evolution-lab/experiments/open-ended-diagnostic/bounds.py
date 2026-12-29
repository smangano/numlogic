"""Post hoc explanation using the public transitions. No change to CLOSE.md.

Consider the statements on which the fixed implication rules were silent.
For inputs of common width n >= 3, let the upper width be at most n-d,
the lower width at least n-e. Then d>e proves both strict comparisons.
For d=e compare widths weakly. Handle all smaller inputs directly.
"""
from collections import Counter
from itertools import product

import probes
from oel import scanner


def properties(rows):
    t = scanner.table([list(pair) for pair in rows])
    def flush(q):
        dest, bit = t[2*q]
        return bit, t[2*dest][1]
    after_one = {q for q, bit in t[1::2]}
    return dict(
        zero=all(bit == 0 for _, bit in t[::2]),
        one=all(bit == 1 for _, bit in t[1::2]),
        nonincrease=all(flush(q)[1] == 0 for q in range(3)),
        nondecrease=all(any(flush(q)) for q in after_one))


def explains(c, tables, facts):
    s, a, b, guard, op, l, r = c
    if op == "=" or (s == "P" and guard not in ("width", "tail")):
        return False
    # For both relational guards, either both inputs are below four
    # or both have the same width n >= 3. Include (0,1) under 'tail'.
    panel = product(range(4), repeat=2) if s == "P" else ((x,x) for x in range(4))
    if any(probes.violates(tables, c, x, y) for x,y in panel):
        return False
    left, right = (facts[a if t[1] == "A" else b] for t in (l,r))
    k, m = int(l[2]), int(r[2])
    # Zero-preserving gives upper x>>k. One-preserving gives lower x>>m.
    if not k or left["zero"]:
        d = k
    elif left["nonincrease"]:
        d = 0
    else:
        return False
    if not m or right["nondecrease"]:
        e = 0
    elif right["one"]:
        e = m
    else:
        return False
    if d > e:
        return True
    if op == "<" or d < e:
        return False
    if l[0] == "w":
        return True
    # A shared positive shift removes the possibly different lowest bit.
    shared = l[3] == r[3] or (guard == "tail" and k >= 1)
    return shared and k == m and (not k or (left["zero"] and right["one"]))


def classify(details, tables):
    facts = [properties(t) for t in tables]
    counts = Counter()
    remaining = []
    for item in details.values():
        if item["category"] != "residual":
            continue
        c = item["claim"]
        if explains(c, tables, facts):
            counts[c[0]] += 1
        else:
            remaining.append(c)
    return counts, remaining


def top_pair(rows):
    """No possible b,1 at the high end can emit two zeros."""
    return all(bit or rows[2*q+1][1] for q, bit in rows)


def common_high_part(a, b):
    """Compare all emissions from position 2 on, including any zero padding."""
    reached = {(0, 0)}
    for _ in range(2):
        reached = {(a[2*i+x][0], b[2*j+x][0]) for i,j in reached for x in (0, 1)}
    pending = list(reached)
    for i, j in pending:
        for x in (0, 1):
            u, left = a[2*i+x]
            v, right = b[2*j+x]
            if left != right:
                return False
            if (u, v) not in reached:
                reached.add((u, v))
                pending.append((u, v))
    return True


def low2(rows, residue, k):
    """Two retained bits need k+2 low digits. Pad each wire with zeros."""
    x = residue
    for length in range(k+2, 2, -1):
        q = out = 0
        for j in range(length):
            q, e = rows[2*q + ((x >> j) & 1)]
            if j:
                out |= e << (j-1)
        x = out
    return x & 3


def explain(c, tables, facts):
    """Return a sufficient proof for the given claim, or None."""
    if explains(c, tables, facts):
        return "width_bounds"
    s, a, b, g, op, l, r = c
    i, j = (a if t[1] == "A" else b for t in (l, r))
    k, m = int(l[2]), int(r[2])
    if (op == "<=" and k == 2 and m == 1 and l[0] == "w" and facts[i]["zero"]
            and top_pair(tables[j]) and (s == "T" or s == "P" and g in ("width","tail"))):
        # No crossing from inputs below four to larger inputs under either pair guard.
        tests = product(range(4), repeat=2) if s == "P" else ((x,x) for x in range(4))
        if all(not probes.violates(tables,c,x,y) for x,y in tests):
            return "top_pair"
    if s != "T" or not facts[i]["zero"]:
        return None
    if op == "<=" and k == 2 and m == 1 and common_high_part(tables[i], tables[j]):
        # floor(A(x)/2) = floor(B(x)/2) <= B(x). Width is monotone.
        return "common_high_part"
    if (op == "<" and g == "odd" and l[0] == "v" and k == m and k in (1,2)
            and facts[j]["one"]):
        # At every position left <= (x >> k) <= right bitwise.
        if all(low2(tables[i],x,k) < low2(tables[j],x,k) for x in range(1,16,2)):
            return "strict_low_bits"
    return None
