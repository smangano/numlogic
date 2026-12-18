"""Exact negative-lattice checks at (period, active count) = (122,77), (141,89).

Run python3 -B experiments/LatticeFixedCrosscheck.py. First recover all reduced
cycles at (19,12). The phase and odd-row bounds are in notes/lattice-2465.md.
All calculations use Python integers. No search output is used as input.
"""

from collections import Counter


def thresholds(q, a, limit):
    """Row b gives floor(x * 2**(q*b/a)) for every possible maximum x."""
    for b in range(a + 1):
        s = q * b
        bound = 1 << (s + 16 * a)
        f = 0
        for k in range(s // a + 16, -1, -1):
            if (f + (1 << k)) ** a <= bound:
                f += 1 << k
        row = [0]
        for x in range(1, limit + 1):
            # x*f/65536 <= target < x*(f+1)/65536, an interval shorter
            # than one. Resolve each potentially crossed integer exactly.
            y = x * f >> 16
            if x * (f + 1) > (y + 1) << 16 and (y + 1) ** a <= x ** a << s:
                y += 1
            row.append(y)
        yield row


def search(q, a):
    d = 3 ** a - 2 ** q
    if d <= 0:
        raise ValueError("negative cycle required")
    min_odd = (3 ** (a - 1) + d - 1) // d
    limit = 1
    while (3 * limit + 2) ** a <= (limit + 1) ** a << q:
        limit += 1
    if limit % 2 == 0:
        limit -= 1  # the maximum must be odd at the chosen phase
    if limit >= 65536:
        raise ValueError("need more precision")
    cut = list(thresholds(q, a, limit))
    nodes = leaves = replays = 0
    cycles = set()

    def replay(start):
        nonlocal replays
        replays += 1
        state = least = start
        b = 0
        for t in range(1, q + 1):
            up = any(x % 2 for x in state)
            b += up
            if b > a or t - b > q - a:
                return
            scale = 3 if up else 1
            state = tuple(x * scale // 2 for x in state)
            if state == start:
                if t == q:
                    cycles.add(least)
                return
            least = min(least, state)

    def leaf(rows, required):
        # Select initial labels in decreasing order. The first chosen
        # must be eligible and the subset must witness every previous A.
        suffix = [0] * (len(rows) + 1)
        for i in reversed(range(len(rows))):
            suffix[i] = suffix[i + 1] | rows[i][2]

        def select(i, chosen, missing):
            if missing & ~suffix[i]:
                return
            if i == len(rows):
                if chosen:
                    replay(chosen)
                return
            x, _, seen, eligible = rows[i]
            if chosen or eligible:
                select(i + 1, (x,) + chosen, missing & ~seen)
            select(i + 1, chosen, missing)

        select(0, (), required)

    def visit(rows, t, b):
        nonlocal nodes, leaves
        nodes += 1
        if nodes > 869984930:
            raise RuntimeError("node budget exceeded")
        if t == q:
            rows = [r for r in rows if r[0] == r[1]]
        if len(rows) <= 6 or t == q:
            if len(rows) > 20:
                raise RuntimeError("unresolved terminal support")
            leaves += 1
            leaf(rows, (1 << b) - 1)
            return
        # Rows contain initial magnitude, current magnitude, witnessed
        # active ticks, and eligibility to be the largest magnitude.
        if b < a:
            table = cut[b + 1]
            bit = 1 << b
            child = []
            union = 0
            for x, y, seen, eligible in rows:
                if y % 2:
                    if y < min_odd:
                        continue
                    seen |= bit
                y = (3 * y) // 2
                eligible = eligible and y << (t + 1) <= table[x]
                if child or eligible:
                    union |= seen
                    child.append((x, y, seen, eligible))
            if union == 2 * bit - 1:
                visit(child, t + 1, b + 1)
        if t and t - b < q - a:
            child = []
            union = 0
            for x, y, seen, eligible in rows:
                if y % 2 == 0 and (child or eligible):
                    union |= seen
                    child.append((x, y // 2, seen, eligible))
            if child and union == (1 << b) - 1:
                visit(child, t + 1, b)

    visit([(x, x, 0, True) for x in range(limit, 0, -1)], 0, 0)
    print(f"{q=} {a=} {limit=} {min_odd=} {nodes=} {leaves=} {replays=}",
          f"cycles={len(cycles)} counts={dict(sorted(Counter(map(len, cycles)).items()))}",
          flush=True)
    return cycles


if __name__ == "__main__":
    if Counter(map(len, search(19, 12))) != {2: 15, 3: 13, 4: 4, 5: 1}:
        raise RuntimeError("period-19 control failed")
    for q, a in ((122, 77), (141, 89)):
        hits = search(q, a)
        if hits:
            raise RuntimeError(f"additional cycles at {q}: {sorted(hits)}")
