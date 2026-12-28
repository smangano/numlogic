"""Fixed schedules for directed state deletion and arc redirection."""

from ctypes import c_int
from dataclasses import asdict
from hashlib import sha256
from random import Random
from struct import pack
from time import monotonic, process_time

if "__file__" in globals():
    from pathlib import Path
    import sys
    here = Path(__file__).resolve().parent
    sys.path[:0] = [str(here.parent / "groupings-expanded"), str(here.parents[1])]

from expanded import CUTS, LIMIT, Engine
from oel.grouping_reader import Joint
from oel.grouping_search import digest, encode

CODE = 1494
WORD = (1, -2, -2, 1, 1, 1)
JOBS = tuple((arm, seed) for arm, n in (("merge", 4), ("redirect", 4), ("walk", 16))
             for seed in range(n))
BATCH = 1_000
WALK = 250_000
RESET = 12
SLACK = 16


def fingerprint(joint):
    return digest(asdict(joint))


def unpack(row):
    return Joint(tuple(map(tuple, row["step"])), tuple(row["label"]), tuple(row["moves"]))


def flat(joint):
    return [i for p, v in zip(joint.step, joint.label) for i in (*p, -1 if v is None else v)]


def edits(table, merge_only):
    """All ordered deletions, then all single redirects, in a fixed order."""
    n = len(table) // 3
    result = [(a, 2, b) for a in range(n) for b in range(n) if b != a]
    if not merge_only:
        result.extend((a, bit, b) for a in range(n) for bit in range(2)
                      for b in range(n) if b != table[3*a+bit])
    return result


def changed(parent, ops):
    """Merge a row by rerouting incoming edges, including the start pointer."""
    table = parent.copy()
    root = 0
    for a, bit, b in ops:
        if bit < 2:
            table[3*a+bit] = b
        else:
            for k in range(0, len(table), 3):
                if table[k] == a:
                    table[k] = b
                if table[k+1] == a:
                    table[k+1] = b
            if root == a:
                root = b
    if root:
        # The accelerator expects root zero. Swap rows AND all references.
        k = 3*root
        table[0:3], table[k:k+3] = table[k:k+3], table[0:3]
        for i in range(len(table)):
            if i % 3 != 2:
                if table[i] == 0:
                    table[i] = root
                elif table[i] == root:
                    table[i] = 0
    return table


class Judge:
    def __init__(self, lib, code, word):
        self.engine = Engine(lib, code)
        self.word = word

    def evaluate(self, parent, ops):
        """Return (status, normalized size, valid reader if any) for one edit list."""
        t = changed(parent, ops)
        e = self.engine
        try:
            n, _ = e.normalized((len(t)//3, (c_int*len(t))(*t)))
            if n > 1024:
                return "memory", n, None
            ne = e.build(n, e.out)
        except OverflowError:
            return "intermediate", 0, None
        if e.cuts.value > CUTS:
            return "cuts", n, None
        # Walk possible destinations backwards. Each edge is labelled by
        # the actual move at its source, even after unrestricted rerouting.
        edges = e.edges[:2*ne]
        sources = edges[::2]
        targets = edges[1::2]
        moves = e.moves[:max(sources)+1]
        live = set(range(len(moves)))
        for m in reversed(self.word):
            live = {i for i, j in zip(sources, targets) if moves[i] == m and j in live}
            if not live:
                break
        if live:
            return "path", n, None
        out = e.out[:3*n]
        child = Joint(tuple(zip(out[::3], out[1::3])),
                      tuple(None if i == -1 else i for i in out[2::3]), tuple(moves))
        return "valid", n, child


def offers(rng, choices, walk, seed, count):
    if not walk:
        if seed:
            rng.shuffle(choices)
        for op in choices:
            yield (op,)
    else:
        for _ in range(count):
            length = (1, 1, 2, 3)[rng.randrange(4)]
            yield tuple(rng.choice(choices) for _ in range(length))


def run(lib, code, word, start, arm, seed, budget=WALK):
    clock, cpu = monotonic(), process_time()
    rng = Random(seed)
    walk = arm == "walk"
    judge = Judge(lib, code, word)
    if judge.evaluate(flat(start), ())[2] != start:
        raise ValueError("bad starting reader")
    current = best = start
    visited = {start}
    log = []
    stale = attempts = 0
    while not walk or attempts < budget:
        table = flat(current)
        choices = edits(table, arm == "merge")
        selected, neighbors = None, [None, None]
        counts = dict(valid=0, path=0, cuts=0, memory=0, intermediate=0)
        seen = [0, 0]
        history = sha256()
        for ops in offers(rng, choices, walk, seed, min(BATCH, budget-attempts)):
            status, n, child = judge.evaluate(table, ops)
            attempts += 1
            counts[status] += 1
            history.update(encode((ops, status, n)))
            if child is None:
                continue
            if n < current.states:
                if selected is None or n < selected[1].states:
                    selected = (ops, child)
            elif walk and n <= best.states + SLACK and child not in visited:
                # Reservoir-sample one available move per non-improving type.
                larger = int(n > current.states)
                seen[larger] += 1
                if rng.randrange(seen[larger]) == 0:
                    neighbors[larger] = (ops, child)
        if walk and selected is None:
            equal, larger = neighbors
            selected = larger if larger and (not equal or rng.randrange(4) == 0) else equal
        row = dict(parent=fingerprint(current), kind="walk" if walk else "greedy",
                   counts=counts, digest=history.hexdigest(), restart=False,
                   ops=None, child=None, size=None)
        log.append(row)
        if selected is not None:
            ops, current = selected
            visited.add(current)
            row.update(ops=ops, child=fingerprint(current), size=current.states)
        elif not walk:
            break
        if current.states < best.states:
            best, stale = current, 0
        else:
            stale += 1
        if walk and stale == RESET:
            current, stale = best, 0
            row["restart"] = True
    return dict(code=code, word=word, arm=arm, seed=seed, attempts=attempts,
                start=fingerprint(start), best=fingerprint(best), states=best.states,
                rounds=log, cpu=process_time()-cpu, elapsed=monotonic()-clock)
