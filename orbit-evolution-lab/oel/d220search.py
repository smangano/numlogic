"""Find local commuting insertions and digit counters from six scanner rows.

Based on Claude's public D2.18 enumeration. Replace the sampled suffixes by
finite sufficient conditions. Lean independently checks the selected witness.
The search has no access to a code number, examples or previous proofs.
"""

from itertools import product

from . import scanner


def validate(plan):
    if (type(plan) is not dict or set(plan) != {"kind", "width", "limit", "pick"}
            or plan["kind"] not in ("block", "counter")):
        raise ValueError("expected a block or counter with width, limit and pick")
    for key in ("width", "limit"):
        if type(plan[key]) is not int or not 1 <= plan[key] <= 3:
            raise ValueError(f"{key} must be in 1..3")
    if type(plan["pick"]) is not int or not 0 <= plan["pick"] < 4096:
        raise ValueError("pick must be a zero-based index below 4096")


def prefix(table, width, word):
    """Return the state and low width outputs after reading width + 1 bits."""
    q = out = 0
    for i in range(width + 1):
        q, bit = table[2*q + ((word >> i) & 1)]
        out |= bit << i
    return q, out >> 1


def _blocks(table, width, limit):
    # x = 2^width (2z+b) + r. One more input bit determines every low
    # output. Equal exit states ensure identical residual scans for every z.
    size = 1 << width
    base = [[prefix(table, width, r + b*size) for b in (0, 1)] for r in range(size)]
    found = set()
    for length in range(1, limit+1):
        n = size << length
        ext = [[prefix(table, width+length, a+b*n) for b in (0, 1)] for a in range(n)]
        for root, first in product(range(size), range(n)):
            image = {root: first}
            todo = [root]
            ok = True
            while ok and todo:
                r = todo.pop()
                for (q, s), (other, t) in zip(base[r], ext[image[r]]):
                    if q != other or (s in image and image[s] != t):
                        ok = False
                        break
                    if s not in image:
                        image[s] = t
                        todo.append(s)
            # Only the least forward domain forced by this root. Require
            # the insertion itself to land back inside the same domain.
            if ok and all(a % size in image for a in image.values()):
                found.add((length, tuple(sorted(image.items()))))
    return [dict(length=j, map=[list(row) for row in image]) for j, image in sorted(found)]


def digit_counter(index):
    """One-based order used by the public Python enumeration."""
    if type(index) is not int or not 1 <= index <= 1024:
        raise ValueError("counter index must be in 1..1024")
    digits = [int(b) for b in f"{index-1:010b}"]
    return dict(index=index, step=digits[:4], pay=digits[4:8], stop=digits[8:])


def score(d, state, x):
    total = 0
    while x:
        edge = 2*state + x % 2
        state, total, x = d["step"][edge], total+d["pay"][edge], x//2
    return total + d["stop"][state]


def _effect(d, width, block):
    """Uniform gain 0 or 1 over a common arbitrary tail, including empty."""
    gain = None
    for r, a in block["map"]:
        word, state, cost = a >> width, a % 2, 0
        for j in range(block["length"]):
            edge = 2*state + ((word >> j) & 1)
            state, cost = d["step"][edge], cost+d["pay"][edge]
        # When y = 0, the leading zeros of the inserted word are absent.
        if (state != r % 2 or cost > 1 or (gain is not None and gain != cost)
                or score(d, a % 2, word) != d["stop"][r % 2]+cost):
            return None
        gain = cost
    return gain


def _credits(table, width, domain, d):
    """Bound score(output) - score(input) on the remaining scanner tail.

    Use nonnegative potentials on reachable (scanner, output reader, input
    reader) triples. A positive cycle precludes a solution to these constraints.
    """
    step, pay, stop = d["step"], d["pay"], d["stop"]
    if any(stop[k] > pay[2*k]+stop[step[2*k]] for k in (0, 1)):
        return None
    starts = []
    for r in domain:
        # The empty upper word must not be charged for a fictitious zero.
        f = scanner.tick(table, r)
        if score(d, f % 2, f >> width) > stop[r % 2]:
            return None
        for b in (0, 1):
            q, s = prefix(table, width, r + (b << width))
            edge = 2*(r % 2)+b
            starts.append(((q, s % 2, step[edge]), pay[edge]))

    todo = [key for key, _ in starts]
    arcs, credit = {}, {}
    while todo:
        key = q, i, j = todo.pop()
        if key in arcs:
            continue
        u, bit = table[2*q]
        flush = bit + 2*table[2*u][1]
        credit[key] = max(0, score(d, i, flush)-stop[j])
        arcs[key] = []
        for b in (0, 1):
            v, a = table[2*q+b]
            child = (v, step[2*i+a], step[2*j+b])
            arcs[key].append((child, pay[2*i+a]-pay[2*j+b]))
            todo.append(child)
    for _ in range(len(arcs)):
        new = {k: max(credit[k], *(delta+credit[v] for v, delta in edges))
               for k, edges in arcs.items()}
        if new == credit:
            if any(credit[k] > bound for k, bound in starts):
                return None
            return [[*k, p] for k, p in sorted(credit.items())]
        credit = new
    return None


def _pairs(table, width, blocks):
    groups = {}
    for i, block in enumerate(blocks):
        domain = tuple(row[0] for row in block["map"])
        groups.setdefault(domain, []).append(i)
    for index in range(1, 1025):
        d = digit_counter(index)
        for domain, ids in groups.items():
            if len(ids) < 2:
                continue
            roles = [[], []]
            for i in ids:
                gain = _effect(d, width, blocks[i])
                if gain is not None:
                    roles[gain].append(i)
            if not all(roles):
                continue
            credits = _credits(table, width, domain, d)
            if credits is not None:
                for charged, neutral in product(roles[1], roles[0]):
                    yield charged, neutral, dict(d, credits=credits)


def search(rows, plan):
    validate(plan)
    table = scanner.table(rows)
    width, limit, pick = (plan[k] for k in ("width", "limit", "pick"))
    blocks = _blocks(table, width, limit)
    stats = dict(width=width, limit=limit, roots=(1 << (2*width))*sum(2**j for j in range(1, limit+1)),
                 blocks=blocks, tested=0, fits=len(blocks))
    args = None
    if plan["kind"] == "block":
        if pick < len(blocks):
            args = dict(width=width, blocks=[blocks[pick]])
    else:
        stats.update(tested=1024, fits=0)
        for a, b, d in _pairs(table, width, blocks):
            if stats["fits"] == pick:
                args = dict(width=width, blocks=[blocks[a], blocks[b]], counter=d)
            stats["fits"] += 1
    return dict(status="candidate" if args else "miss", args=args, trace=[stats])
