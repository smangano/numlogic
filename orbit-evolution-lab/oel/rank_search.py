"""M14: finite synthesis of binary ranks from the six scanner rows.

Only the candidate generator is new. The M11 product producer and checker
still supply the all-input result. A failed sample can only reject a claim.
"""

from . import driver, scanner


def shapes(n):
    """Generate one transition tuple per reachable rooted binary DFA.

    As in claude/automata/mach.py, number states in order of discovery
    while reading rows 0, 1, ... of each state in turn. Every new state
    must be introduced before its own rows are reached.
    """
    if type(n) is not int or n < 1:
        raise ValueError("expected a positive state count")

    def extend(prefix, seen):
        i = len(prefix)
        if i == 2*n:
            if seen == n:
                yield prefix
            return
        if i // 2 >= seen or n - seen > 2*n - i:
            return
        for dest in range(min(n, seen + 1)):
            yield from extend(prefix + (dest,), max(seen, dest + 1))

    yield from extend((), 1)


def search(rows):
    """Return (verified evidence or None, deterministic counts).

    Order: size, total ticks, delay, shape, integer emission mask.
    Bit i of the mask is the emission on row i. Each unsupported
    submission is counted separately, never treated as a refutation.
    """
    table = scanner.table(rows)
    paths = [scanner.orbit(table, x, 4) for x in range(64)]
    stats = dict(attempts=0, submitted=0, refuted=0, unsupported=0, verified=0)
    for n in range(1, 4):
        for depth in range(1, 5):
            for delay in range(depth):
                # These inputs do not satisfy the return alternative.
                drops = [(p[0], p[1]) for p in paths if p[delay] != p[depth]]
                for shape in shapes(n):
                    for mask in range(1 << (2*n)):
                        stats["attempts"] += 1
                        rank = [[q, (mask >> i) & 1] for i, q in enumerate(shape)]
                        args = dict(rank=rank, delay=delay, period=depth-delay)
                        if any(driver._rank(args, y) >= driver._rank(args, x)
                               for x, y in drops):
                            continue
                        claim = dict(format=driver.CLAIM, rows=rows, method="binary", args=args)
                        stats["submitted"] += 1
                        packet = driver.produce(claim)
                        result = driver.check(claim, packet)
                        verdict = result["verdict"]
                        if verdict not in ("verified", "refuted", "unsupported"):
                            raise RuntimeError(f"Unexpected binary verdict: {result}")
                        stats[verdict] += 1
                        if verdict == "verified":
                            return packet, stats
    return None, stats
