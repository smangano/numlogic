"""Two policies over the same structural archive. No target word is supplied."""

from hashlib import sha256
from time import monotonic, process_time

# The isolated worker imports both modules from its in-memory source bundle.
if "__file__" in globals():
    from pathlib import Path
    import sys
    here = Path(__file__).resolve().parent
    sys.path[:0] = [str(here.parent / "groupings-expanded"), str(here.parents[1])]

from expanded import (ATTEMPTS, BANDS, CAPS, CUTS, FIELDS, LIMIT, Engine, EDITS,
                      encode, identity, shape, stream, unpack)

ARMS = ("score", "coin")
RUNS = tuple((arm, seed) for seed in range(8, 24) for arm in ARMS)


def run(lib, code, arm, seed, attempts=ATTEMPTS):
    start, wall = process_time(), monotonic()
    if (arm, seed) not in RUNS or not 1 <= attempts <= ATTEMPTS:
        raise ValueError("unexpected run")
    engine = Engine(lib, code)
    draw, choose, mutate, replace = (stream(seed, label)
        for label in ("fresh", "parent", "edit", "replacement"))
    records, elites, cells, seen, best = [], [], {}, {}, {}

    for at in range(1, attempts + 1):
        parents = ()
        if at == 1:
            kind = "base"
        elif at <= 16 or at % 8 == 0:
            kind = "fresh"
        else:
            kind = mutate.choice(EDITS)
            parents = tuple(choose.choice(elites) for _ in range(2 if kind == "join" else 1))
        row = [kind, [p.at for p in parents], (), "impossible", 0, 0, None]
        records.append(row)
        try:
            raw = engine.proposal(kind, parents, None, draw, mutate, row)
            if raw is None:
                continue
            n, peak = engine.normalized(raw)
            row[4:6] = peak, n
            if n > BANDS[-1]:
                row[3] = "memory"
                continue
            token = sha256(memoryview(engine.out).cast("B")[:12*n]).digest()
            if token in seen:
                row[3], row[6] = "duplicate", seen[token]
                continue
            candidate, data = engine.evaluate(n, at)
            row[4] = max(peak, engine.forward.value)
            if candidate is None:
                row[3], row[6] = "cuts", engine.cuts.value
                continue
        except OverflowError:
            row[3], row[4] = "intermediate", LIMIT
            continue

        seen[token] = at
        row[3], row[6] = "admitted", data
        if at == 1:
            fixed = n
        key = shape(candidate.joint), next(b for b in BANDS if n <= b)
        slot = cells.setdefault(key, len(elites))
        if slot == len(elites):
            elites.append(candidate)
        else:
            keep = (candidate.key < elites[slot].key if arm == "score"
                    else replace.getrandbits(1) == 1)
            if keep:
                elites[slot] = candidate
        # Retain the old reporting fields. These never affect proposal choices.
        for cap in CAPS:
            if n <= cap and (cap not in best or candidate.key < best[cap].key):
                best[cap] = candidate
    winners = {str(cap): dict(at=p.at, sha256=sha256(p.key[-1]).hexdigest())
               for cap, p in best.items()}
    return dict(code=code, arm=arm, seed=seed, budget=attempts, fixed=fixed,
                winners=winners, stop="attempts", fields=FIELDS, log=records,
                cpu=process_time()-start, elapsed=monotonic()-wall)
