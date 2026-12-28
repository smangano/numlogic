"""Summarize each frozen ledger once. Usage: python3 -B -S stats.py locked stats.json

Caps are cumulative, including the unrestricted 1024-state diagnostic. Cell
keys use disjoint bands. The two occupancy counts describe the same admitted
population under both descriptors, regardless of which policy sampled parents.
Paired comparisons count only strict differences in the exact rate.
"""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import expanded


QUARTER = Fraction(1, 4)
ARCHIVES = ("evolution", "structure")
DIRECT = ("directed", "uniform")


def checked_shape(joint):
    """Independent scan of canonical naturals including the empty word."""
    sizes = Counter(map(joint.vertex, range(256)))
    moves = [joint.moves[v] for v in sizes]
    shape = (moves.count(1), moves.count(-2), moves.count(0), max(sizes.values()))
    if sum(shape[:3]) != len(sizes) or shape != expanded.shape(joint):
        raise ValueError("inconsistent structure descriptor")
    return shape


def route(at, admitted):
    """Topologically ordered ancestry, sharing repeated ancestors of joins."""
    pending = [at]
    visited = set()
    while pending:
        i = pending.pop()
        if i not in visited:
            visited.add(i)
            pending.extend(admitted[i]["parents"])
    return [admitted[i] for i in sorted(visited)]


def summarize(run):
    arm = run["arm"]
    log = run["log"]
    attempts = len(log)
    if tuple(run["fields"]) != expanded.FIELDS or run["budget"] != expanded.ATTEMPTS:
        raise ValueError("wrong ledger schema or attempt budget")
    if not 1 <= attempts <= run["budget"]:
        raise ValueError("attempt count outside budget")
    expected_stop = "attempts"
    if arm == "uniform" and log[-1][3] != "admitted":
        expected_stop = "uniform-" + log[-1][3]
    elif arm == "directed" and attempts < run["budget"]:
        expected_stop = "exhausted"
    elif attempts != run["budget"]:
        raise ValueError("incomplete run")
    if run["stop"] != expected_stop:
        raise ValueError("inconsistent stop reason")

    status, joins = Counter(), Counter()
    sampled = set()
    cells = {name: set() for name in ARCHIVES}
    admitted, best, winners = {}, {}, {}
    first = {str(cap): None for cap in expanded.BANDS}
    first_at_most = first.copy()
    peak = max_admitted = 0
    identities = set()
    for at, (kind, parents, _, outcome, work, n, data) in enumerate(log, 1):
        if (at == 1) != (kind == "base") or (at == 1 and
                (outcome != "admitted" or n != run["fixed"])):
            raise ValueError("invalid base")
        arity = 0 if kind in ("base", "fresh") else 2 if kind == "join" else 1
        if len(parents) != arity or any(p not in admitted for p in parents):
            raise ValueError(f"invalid parents at attempt {at}")
        sampled.update(parents)
        peak = max(peak, work)
        status[outcome] += 1
        if kind == "join":
            joins[outcome] += 1
        if outcome == "duplicate" and data not in admitted:
            raise ValueError(f"invalid duplicate reference at attempt {at}")
        if outcome != "admitted":
            continue

        joint = expanded.unpack(data)
        if n != joint.states or not run["fixed"] <= n <= expanded.BANDS[-1]:
            raise ValueError(f"inconsistent memory at attempt {at}")
        shape = checked_shape(joint)
        band = next(b for b in expanded.BANDS if n <= b)
        cells["evolution"].add((band, data["missing"]))
        cells["structure"].add((band, shape))
        max_admitted = max(max_admitted, n)
        admitted[at] = dict(at=at, kind=kind, parents=parents, states=n)
        rho, k = Fraction(data["rate"]), Fraction(data["K"])
        key = (rho, k, data["A"], n, data["cuts"], expanded.identity(joint))
        digest = sha256(key[-1]).hexdigest()
        if digest in identities:
            raise ValueError(f"duplicate admission at attempt {at}")
        identities.add(digest)
        for cap in expanded.BANDS:
            if n > cap:
                continue
            c = str(cap)
            if rho < QUARTER and first[c] is None:
                first[c] = at
            if rho <= QUARTER and first_at_most[c] is None:
                first_at_most[c] = at
            if c not in best or key < best[c]:
                best[c] = key
                winners[c] = dict(at=at, sha256=digest, states=n, memory=n,
                                  groups=len(joint.moves), rows=data["cuts"],
                                  cuts=data["cuts"], edges=data["edges"],
                                  forward=data["forward"], rho=str(rho), K=str(k),
                                  A=data["A"], missing=data["missing"], shape=shape)

    registered = {str(c): {field: winners[str(c)][field] for field in ("at", "sha256")}
                  for c in expanded.CAPS}
    if registered != run["winners"]:
        raise ValueError("recomputed winners disagree with ledger")
    for winner in winners.values():
        path = route(winner["at"], admitted)
        winner.update(route=path, ancestral_max=max(p["states"] for p in path))
    rejected = attempts - status["admitted"]
    return dict(arm=arm, seed=run["seed"], stop=run["stop"], fixed=run["fixed"],
                attempts=attempts, cpu=run["cpu"], elapsed=run["elapsed"],
                status=status, rejected=rejected, rejection_rate=rejected/attempts,
                peak=peak, max_admitted=max_admitted, parents=len(sampled),
                cells={name: len(keys) for name, keys in cells.items()},
                joins=dict(attempts=sum(joins.values()), distinct=joins["admitted"],
                           status=joins),
                first=first, first_at_most=first_at_most, winners=winners)


def paired(runs):
    def rate(arm, seed, cap):
        name = f"{arm}-{0 if arm in DIRECT else seed}"
        return Fraction(runs[name]["winners"][str(cap)]["rho"])

    for arm in ARCHIVES:
        for against in DIRECT + expanded.ARMS:
            if arm == against:
                continue
            for cap in expanded.BANDS:
                deltas = [rate(arm, i, cap) - rate(against, i, cap) for i in range(8)]
                yield dict(arm=arm, against=against, cap=cap,
                           wins=sum(x < 0 for x in deltas), ties=deltas.count(0),
                           losses=sum(x > 0 for x in deltas))


def report(directory):
    manifest = json.loads((directory / "manifest.json").read_bytes())
    expected = {f"{arm}-{seed}": (arm, seed) for arm, seed in expanded.RUNS}
    if Counter(r["name"] for r in manifest["runs"]) != Counter(expected.keys()):
        raise ValueError("missing, duplicate or unexpected run")
    runs = {}
    for entry in manifest["runs"]:
        name = entry["name"]
        with gzip.open(directory / f"{name}.json.gz", "rb") as source:
            raw = source.read()
        if sha256(raw).hexdigest() != entry["sha256"]:
            raise ValueError(f"{name}: digest mismatch")
        run = json.loads(raw)
        del raw
        if run["code"] != manifest["code"] or (run["arm"], run["seed"]) != expected[name]:
            raise ValueError(f"{name}: run identity mismatch")
        runs[name] = summarize(run)
        del run
    return dict(code=manifest["code"], caps=expanded.BANDS, runs=runs,
                paired=list(paired(runs)))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.write_text(json.dumps(report(args.directory), indent=2, sort_keys=True,
                                      allow_nan=False) + "\n")
