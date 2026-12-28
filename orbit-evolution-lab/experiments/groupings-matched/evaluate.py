"""After locking, independently recover every hit, including non-parents."""

from base64 import b64decode
from concurrent.futures import ProcessPoolExecutor
from ctypes import CDLL
from struct import unpack
from fractions import Fraction
import gzip
from hashlib import sha256
import json
from math import comb
from pathlib import Path
import sys

from matched import (ATTEMPTS, BANDS, FIELDS, LIMIT, RUNS, Engine, encode,
                     identity, shape, stream)

CAP = 64
WORD = (1, -2, -2, 1, 1, 1)


def tail(b, c):
    """Upper tail in the direction fixed before the matched runs."""
    n = b + c
    return Fraction(sum(comb(n, i) for i in range(b, n+1)), 1 << n)


def paired(runs):
    flags = {(r["seed"], r["arm"]): r["first"] is not None for r in runs}
    if len(runs) != len(RUNS) or set(flags) != {(s, a) for a, s in RUNS}:
        raise ValueError("missing pair or repeated run")
    pairs = [(flags[s, "score"], flags[s, "coin"]) for s in range(8, 24)]
    b, c = pairs.count((True, False)), pairs.count((False, True))
    p = tail(b, c)
    return dict(score_only=b, coin_only=c, both=pairs.count((True, True)),
                neither=pairs.count((False, False)), p_num=p.numerator, p_den=p.denominator)


def excludes(moves, edges):
    starts = set(range(len(moves)))
    for m in reversed(WORD):
        starts = {i for i, j in edges if j in starts and moves[i] == m}
    return not starts


def evaluate(job):
    folder, library, entry, arm, seed, code, count = job
    name = f"{arm}-{seed}"
    raw = gzip.decompress((folder/(name+".json.gz")).read_bytes())
    if entry["name"] != name or sha256(raw).hexdigest() != entry["sha256"]:
        raise ValueError("bad digest or run order")
    d = json.loads(raw)
    if ((d["arm"], d["seed"], d["code"], d["budget"]) != (arm, seed, code, count) or
            tuple(d["fields"]) != FIELDS or len(d["log"]) != count or d["stop"] != "attempts"):
        raise ValueError("wrong ledger or incomplete search")
    engine = Engine(CDLL(str(library)), code)
    cells, ranks, seen = {}, {}, {}
    rng = stream(seed, "replacement")
    hits, tested, changes = [], 0, 0
    for at, (_, _, _, status, peak, n, data) in enumerate(d["log"], 1):
        if status == "duplicate" and data not in seen:
            raise ValueError("bad duplicate")
        if status != "admitted":
            continue
        table = b64decode(data["table"], validate=True)
        if len(table) != n*6 or not (d["fixed"] <= n <= BANDS[-1] and n <= peak <= LIMIT):
            raise ValueError("bad reader size")
        engine.out[:3*n] = unpack(f"<{3*n}h", table)
        if not 0 < len(data["moves"]) <= n:
            raise ValueError("bad move count")
        engine.moves[:len(data["moves"])] = data["moves"]
        child, record = engine.evaluate(n, at)
        if not child or data != json.loads(encode(record)):
            raise ValueError(f"{name} attempt {at} graph or score mismatch")
        seen[at] = sha256(identity(child.joint)).digest()
        cell = shape(child.joint), next(b for b in BANDS if n <= b)
        if cell not in cells:
            cells[cell] = at
            ranks[cell] = child.key
        elif (child.key < ranks[cell] if arm == "score" else rng.getrandbits(1)):
            cells[cell] = at
            ranks[cell] = child.key
            changes += 1
        if n <= CAP:
            tested += 1
            if excludes(child.joint.moves, child.edges):
                hits.append((n, at))
    if len(set(seen.values())) != len(seen):
        raise ValueError("duplicate admission")
    smallest, best = min(hits, default=(None, None))
    return dict(seed=seed, arm=arm, cells=len(cells), replacements=changes, admitted=len(seen),
                tested=tested, hits=[i for _, i in hits], first=hits[0][1] if hits else None,
                smallest=smallest, smallest_at=best)


def report(directory, library):
    manifest = json.loads((directory/"manifest.json").read_bytes())
    code, budget = manifest["code"], manifest["budget"]
    if (code, budget) not in ((1494, ATTEMPTS), (21566, 96)) or len(manifest["runs"]) != len(RUNS):
        raise ValueError("unexpected manifest")
    if code == 1494 and not (directory / "prefixes.json").is_file():
        raise ValueError("lock before evaluating")
    jobs = [(directory, library.resolve(), entry, a, s, code, budget)
            for entry, (a, s) in zip(manifest["runs"], RUNS)]
    with ProcessPoolExecutor(max_workers=4) as pool:
        runs = list(pool.map(evaluate, jobs))
    return dict(code=code, budget=budget, runs=runs)


if __name__ == "__main__":
    print(json.dumps(report(*map(Path, sys.argv[1:])), indent=2, sort_keys=True))
