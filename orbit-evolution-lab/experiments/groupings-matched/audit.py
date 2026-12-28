"""Replay the paired archives and public six-move endpoint from locked logs.

No native code. Use the recorded score components when replaying cell decisions.
Rebuild the actual one-tick graph and check move labels for every eligible reader.
"""

from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from matched import ATTEMPTS, BANDS, FIELDS, RUNS, identity, unpack
from oel.grouping_edits import EDITS
from oel.grouping_graph import admits
from oel.grouping_product import move_pairs, product, scanner
from oel.grouping_search import stream


WORD = (1, -2, -2, 1, 1, 1)
CAP = 64


def cell(reader):
    """Count all 256 labels by scanning each integer separately."""
    sizes = Counter(reader.vertex(x) for x in range(256))
    groups = Counter(reader.moves[v] for v in sizes)
    return (groups[1], groups[-2], groups[0], max(sizes.values()),
            next(b for b in BANDS if reader.states <= b))


def replay(run):
    arm, seed, code = run["arm"], run["seed"], run["code"]
    draw = stream(seed, "parent")
    replace = stream(seed, "replacement")
    rows = scanner(code)
    slots, parents, ranks = {}, [], {}
    admissions = tested = changes = 0
    hits = []
    for at, (kind, ids, _, status, _, n, data) in enumerate(run["log"], 1):
        if at == 1:
            kinds, draws = ("base",), 0
        elif at <= 16 or at % 8 == 0:
            kinds, draws = ("fresh",), 0
        else:
            kinds, draws = EDITS, 2 if kind == "join" else 1
        if kind not in kinds or ids != [parents[draw.randrange(len(parents))] for _ in range(draws)]:
            raise ValueError(f"{arm}-{seed} attempt {at}: unexpected edit schedule or parents")
        if status != "admitted":
            continue
        reader = unpack(data)
        if reader.states != n:
            raise ValueError(f"{arm}-{seed} attempt {at}: inconsistent memory")
        admissions += 1
        slot = slots.setdefault(cell(reader), len(slots))
        if arm == "score":
            rank = (Fraction(data["rate"]), Fraction(data["K"]), data["A"],
                    n, data["cuts"], identity(reader))
            keep = slot not in ranks or rank < ranks[slot]
            if keep:
                ranks[slot] = rank
        else:
            keep = slot == len(parents) or replace.getrandbits(1)
        if slot == len(parents):
            parents.append(at)
        elif keep:
            parents[slot] = at
            changes += 1

        # Test even a proposal that never won a cell.
        if n <= CAP:
            tested += 1
            move_pairs(rows, reader)
            graph = product(code, reader)
            if (len(graph.step), len(graph.edges)) != (data["forward"], data["edges"]):
                raise ValueError(f"{arm}-{seed} attempt {at}: inconsistent product")
            if not admits(reader.moves, graph.edges, WORD):
                hits.append((n, at))
    size, best = min(hits, default=(None, None))
    return dict(arm=arm, seed=seed, admitted=admissions, tested=tested,
                cells=len(slots), replacements=changes, hits=[i for _, i in hits],
                first=hits[0][1] if hits else None, smallest=size, smallest_at=best)


def check(job):
    directory, entry, code, budget, arm, seed = job
    name = f"{arm}-{seed}"
    raw = gzip.decompress((directory / (name + ".json.gz")).read_bytes())
    if entry["name"] != name or sha256(raw).hexdigest() != entry["sha256"]:
        raise ValueError(f"{name}: wrong ledger or digest")
    run = json.loads(raw)
    if ((run["code"], run["arm"], run["seed"], tuple(run["fields"])) != (code, arm, seed, FIELDS)
            or run["budget"] != budget or len(run["log"]) != budget or run["stop"] != "attempts"):
        raise ValueError(f"{name}: inconsistent header or incomplete run")
    return replay(run)


def audit(directory):
    manifest = json.loads((directory / "manifest.json").read_bytes())
    code, budget = manifest["code"], manifest["budget"]
    if (code, budget) not in ((1494, ATTEMPTS), (21566, 96)) or len(manifest["runs"]) != len(RUNS):
        raise ValueError("unexpected experiment")
    jobs = [(directory, entry, code, budget, arm, seed)
            for entry, (arm, seed) in zip(manifest["runs"], RUNS)]
    with ProcessPoolExecutor(max_workers=4) as pool:
        return dict(code=code, budget=budget, runs=list(pool.map(check, jobs)))


if __name__ == "__main__":
    print(json.dumps(audit(Path(sys.argv[1])), indent=2, sort_keys=True))
