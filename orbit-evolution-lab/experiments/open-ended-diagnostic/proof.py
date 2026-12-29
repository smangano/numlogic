"""D1 universal checker for value and width order through two ticks.

A column is a pair of input bits, least significant first. The same bit is
used twice for S/T. All finite column words are legal, including empty and
high-zero padded words. A scanner's third and later zero-tail emissions are
zero from every state, so padding each wire forever agrees with the shortest
word convention. Stage j (zero based) starts on column j and drops its first
emission. Output bit i of a k-tick term is therefore ready on column i+k.

A certificate is a finite invariant of rows
[age, guard, order, lag, left0, left1, right0, right1]. Age saturates at 2.
Guard means the input prefix satisfies the premise if stopped now. Order is
the sign of the aligned comparison to date. Lag holds the last H-k bits of
the faster wire, oldest high, H the larger horizon. The last four entries
are the two scanner states per side, unused entries zero.

For n columns a single tick has at most n+1 result bits, hence both results
fit in n+H bits. With latency H, appending 2H zeros suffices. Check this
termination condition at *every* invariant row, in addition to closure
under each possible next column. Induction then covers all natural inputs.
The trusted check is Python verification, not a Lean formalization.
"""


def applicable(claim):
    """Syntactic coverage only. Does not inspect the tables or try a proof."""
    if not isinstance(claim, (list, tuple)) or len(claim) != 7:
        return False
    scope, a, b, guard, op, left, right = claim
    if scope not in ("S", "P", "T") or op not in ("=", "<=", "<"):
        return False
    if type(a) is not int or type(b) is not int or a < 0:
        return False
    if (b <= a if scope == "T" else b != -1):
        return False
    if guard not in ("-", "even", "odd", "wide"):
        if scope != "P" or guard not in ("tail", "width"):
            return False
    for t in (left, right):
        if type(t) is not str or len(t) != 4 or t[0] not in "vw" or t[2] not in "012":
            return False
        if t[1] != "A" and not (scope == "T" and t[1] == "B" and t[2] != "0"):
            return False
        if t[3] != "x" and not (scope == "P" and t[3] == "y"):
            return False
    return left[0] == right[0]


def _table(rows):
    if len(rows) != 6:
        raise ValueError("expected six rows")
    for q, bit in rows:
        if type(q) is not int or type(bit) is not int or q not in range(3) or bit not in (0, 1):
            raise ValueError("bad transition")
    for q in range(3):
        for _ in range(2):
            q = rows[2*q][0]
        if rows[2*q][1]:
            raise ValueError("nonsilent zero tail")
    return rows


def _machine(claim, tables):
    """Search transitions. Unroll the two stages on each wire."""
    scope, a, b, guard, op, left, right = claim
    lrows = _table(tables[a if left[1] == "A" else b])
    rrows = _table(tables[a if right[1] == "A" else b])
    l, r = int(left[2]), int(right[2])
    depth, gap = max(l, r), abs(l-r)
    widths = left[0] == "w"
    start = (0, int(guard not in ("odd", "wide")), 0, 0, 0, 0, 0, 0)
    alphabet = ((0, 0), (0, 1), (1, 0), (1, 1)) if scope == "P" else ((0, 0), (1, 1))

    def advance(state, x, y):
        age, ok, order, lag, p, q, s, t = state
        if guard == "even" and not age:
            ok = 1-x
        elif guard == "odd" and not age:
            ok = x
        elif guard == "wide" and age == 2:
            ok |= x
        elif guard == "tail" and age:
            ok &= int(x == y)
        elif guard == "width" and (x or y):
            ok = x & y

        u = x if left[3] == "x" else y
        v = x if right[3] == "x" else y
        if l:
            p, u = lrows[2*p+u]
            if not age:
                u = 0
            elif l == 2:
                q, u = lrows[2*q+u]
        if r:
            s, v = rrows[2*s+v]
            if not age:
                v = 0
            elif r == 2:
                t, v = rrows[2*t+v]

        # While age < depth the slower wire's output is discarded.
        if l < r:
            u, lag = divmod(2*lag + u, 1 << gap)
        elif r < l:
            v, lag = divmod(2*lag + v, 1 << gap)
        if age >= depth and (u != v or (widths and u)):
            order = u-v
        return min(2, age+1), ok, order, lag, p, q, s, t

    def fails(state):
        if not state[1]:
            return False
        for _ in range(2*depth):
            state = advance(state, 0, 0)
        order = state[2]
        if op == "=":
            return order != 0
        return order > 0 if op == "<=" else order >= 0

    return start, alphabet, advance, fails


def produce(claim, tables, limit=2048):
    """Explore at most limit distinct states. Retain one prefix per state."""
    if not applicable(claim):
        return {"kind": "unsupported"}
    if type(limit) is not int or limit < 0:
        raise ValueError("expected a natural state limit")
    if not limit:
        return {"kind": "exhausted"}
    start, alphabet, advance, fails = _machine(claim, tables)
    prefixes = {start: (0, 0, 1)}
    queue = [start]
    for state in queue:
        x, y, place = prefixes[state]
        if fails(state):
            return {"kind": "counterexample", "x": x, "y": y}
        for i, j in alphabet:
            nxt = advance(state, i, j)
            if nxt not in prefixes:
                if len(queue) >= limit:
                    return {"kind": "exhausted"}
                prefixes[nxt] = x + i*place, y + j*place, place*2
                queue.append(nxt)
    return {"kind": "proof", "certificate": list(map(list, queue))}


def verify(claim, tables, certificate):
    """Check induction independently. No producer transitions or search."""
    if not applicable(claim) or type(certificate) is not list:
        return False
    scope, a, b, guard, op, left, right = claim
    machines = {"A": _table(tables[a])}
    if scope == "T":
        machines["B"] = _table(tables[b])
    height = max(int(left[2]), int(right[2]))
    distance = abs(int(left[2])-int(right[2]))
    domains = (range(3), range(2), range(-1, 2), range(2**distance)) + (range(3),)*4
    invariant = set()
    for row in certificate:
        if type(row) is not list or len(row) != 8:
            return False
        if any(type(n) is not int or n not in d for n, d in zip(row, domains)):
            return False
        invariant.add(tuple(row))
    empty = (0, int(guard in ("-", "even", "width", "tail")), 0, 0, 0, 0, 0, 0)
    if len(invariant) != len(certificate) or empty not in invariant:
        return False

    def step(state, x, y):
        age, premise, cmp, delay, *registers = state
        if guard in ("even", "odd") and age == 0:
            premise = int((x == 1) == (guard == "odd"))
        if guard == "wide" and age > 1 and x:
            premise = 1
        if guard == "tail" and age > 0 and x != y:
            premise = 0
        if guard == "width":
            if x != y:
                premise = 0
            elif x == 1:
                premise = 1

        pair = []
        for side, term in enumerate((left, right)):
            bit = y if term[3] == "y" else x
            rows, count = machines[term[1]], int(term[2])
            for level in range(count):
                index = 2*side + level
                registers[index], bit = rows[(registers[index] << 1) | bit]
                if age == level:
                    bit = 0  # startup emission, no downstream input yet
                    break
            if height > count:
                old = delay
                delay = ((old << 1) | bit) & ((1 << distance) - 1)
                bit = old >> (distance-1)
            pair.append(bit)
        if age >= height:
            if pair == [1, 0]:
                cmp = 1
            elif pair == [0, 1]:
                cmp = -1
            elif left[0] == "w" and pair == [1, 1]:
                cmp = 0  # highest set bits coincide
        return age + int(age < 2), premise, cmp, delay, *registers

    zero = {}
    for state in invariant:
        for x in (0, 1):
            for y in ((0, 1) if scope == "P" else (x,)):
                child = step(state, x, y)
                if child not in invariant:
                    return False
                if x == y == 0:
                    zero[state] = child
    accepted = {"=": (0,), "<": (-1,), "<=": (-1, 0)}[op]
    for state in invariant:
        if state[1]:
            end = state
            for _ in range(height * 2):
                end = zero[end]
            if end[2] not in accepted:
                return False
    return True


def controls():
    """Synthetic truths. A emits the current bit, B the previous bit.
    Dropping the first emission gives A(x)=x//2 and B(x)=x. Thus A never
    increases value or width. Equal tails give A(x)=A(y), so either two
    or three applications to x are bounded by A(y) under that premise.
    """
    tables = [[[0, 0], [0, 1]] * 3, [[0, 0], [1, 0], [0, 1], [1, 1], [0, 0], [1, 0]]]
    cases = []
    for k in (2, 3):
        for claim in (
            ["S", 0, -1, "-", "<=", f"wA{k}x", "wA0x"],
            ["P", 0, -1, "tail", "<=", f"vA{k}x", "vA1y"],
            ["T", 0, 1, "-", "<=", f"vA{k}x", "vB1x"],
        ):
            expected = k == 2
            declared = applicable(claim)
            result = produce(claim, tables)
            kind = result["kind"]
            if declared != expected or kind not in (("proof", "exhausted") if expected else ("unsupported",)):
                raise AssertionError((claim, expected, declared, kind))
            if kind == "proof" and not verify(claim, tables, result["certificate"]):
                raise AssertionError(("control replay failed", claim))
            cases.append(dict(claim=claim, expected=expected, declared=declared,
                              kind=kind, verified=kind == "proof"))

    # Supplied by hand, independently of search. Equal tails imply equal
    # second iterates. After a tail mismatch any order is allowed forever.
    claim = ["P", 0, -1, "tail", "=", "vA2x", "vA2y"]
    supplied = [[age, guard, sign, 0, 0, 0, 0, 0] for age, guard, sign in
                [(0, 1, 0), (1, 1, 0), (2, 1, 0), (2, 0, -1), (2, 0, 0), (2, 0, 1)]]
    if not verify(claim, tables, supplied) or verify(claim, tables, supplied[:-1]):
        raise AssertionError("supplied invariant or damage check failed")
    count = sum(case["declared"] for case in cases)
    proved = sum(case["verified"] for case in cases)
    return dict(tables=tables, cases=cases, applicable=count, verified=proved,
                unsupported=len(cases)-count, fraction=proved/count if count else None,
                manual=dict(claim=claim, certificate=supplied, accepted=True, damage_rejected=True))
