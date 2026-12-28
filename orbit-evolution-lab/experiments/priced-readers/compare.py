"""Replay the three policies against saved, checked, frozen reader scores."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from math import comb, inf
from pathlib import Path
from random import Random
from statistics import mean, median

from readers import CODES, pool, signature
from verify import GEN, MODULES, ROOT, THEOREMS, kernel, validate

BUDGET, POPULATION, PAIRS = 64, 8, 32


def genes(spec):
    return spec[0], spec[1], tuple(spec[2:])


def distance(a, b):
    return sum(x != y for x, y in zip(a, b))


def query_order(method, specs, seed, origins):
    """A generator receives only the slack for the reader it just proposed."""
    order = list(range(len(specs)))
    if method == "enumerate":
        for i in order:
            origins.append(method)
            yield i
        return
    rng = Random(seed)
    rng.shuffle(order)
    if method == "random":
        for i in order:
            origins.append(method)
            yield i
        return
    if method != "evolution":
        raise ValueError(method)

    choices = [genes(s) for s in specs]
    lookup = {g: i for i, g in enumerate(choices)}
    available = set(order)
    live = []

    def tournament():
        # Random sample order breaks ties.
        return min(rng.sample(live, 3), key=lambda pair: pair[1])[0]

    def child():
        a = choices[tournament()]
        if rng.random() < 0.5:
            b = choices[tournament()]
            mask = rng.randrange(1, 7)
            cross = tuple(x if mask & (1 << j) else y
                          for j, (x, y) in enumerate(zip(a, b)))
            candidate = lookup.get(cross)
            if candidate in available:
                origins.append('crossover')
                return candidate
        # Uniform over unseen, admissible neighbors of the first parent.
        candidates = [i for i, g in enumerate(choices) if i in available
                      and distance(a, g) == 1]
        if candidates:
            origins.append('mutation')
            return rng.choice(candidates)
        return None

    for t in range(len(order)):
        i = child() if t >= POPULATION and (t+1) % 8 else None
        if i is None:
            origins.append('initial' if t < POPULATION else
                           'fresh' if (t+1) % 8 == 0 else 'fallback')
            i = next(j for j in order if j in available)
        available.remove(i)
        score = yield i
        live.append((i, score))
        live = live[-POPULATION:]


def require(condition, msg):
    if not condition:
        raise ValueError(msg)


def load(folder, code):
    """Tie signed-off results to the readers, certificates and local source files.

    This audits saved measurements. Re-run verify.py for a fresh kernel check.
    """
    census = json.loads((folder / f"pool-{code}.json").read_text())
    checks = json.loads((folder / f"check-{code}.json").read_text())
    require(checks.get("lean_version") == kernel._PIN, "wrong verifier version")
    for path in [GEN, GEN.with_name("template.lean"),
                 *(ROOT / "lean" / f"{module}.lean" for module in MODULES)]:
        require(sha256(path.read_bytes()).hexdigest() == checks["source_sha256"][path.name],
                f"verification source changed: {path.name}")
    counts, space = pool(code)
    rows = census["rows"]
    require(census["code"] == code and census["counts"] == counts and len(rows) == len(space),
            "wrong pool")
    proofs = {r["file"]: r for r in checks["results"]}
    require(len(proofs) == len(checks["results"]), "duplicate verification result")
    for i, (row, (spec, dfa, graph)) in enumerate(zip(rows, space)):
        require((row["id"], tuple(row["spec"]), row["dfa"], row["states"], row["joint"]) ==
                (i, spec, signature(dfa), len(dfa)//2, len(graph[1])), "wrong reader")
        row["accepted"] = False
        row["check_cpu"] = 0
        if row["status"] != "integer":
            require("file" not in row, "unexpected file")
            continue
        file = row["file"]
        require(file == f"c{code}-{i:03}.json" and row["slack"] == 0, "wrong candidate")
        report = proofs.pop(file)
        raw = (folder / file).read_bytes()
        require(sha256(raw).hexdigest() == report["sha256"], f"changed {file}")
        require(validate(raw) == (code, row["states"]) and tuple(json.loads(raw)["dfa"]) == dfa,
                "proof belongs to a different reader")
        row["check_cpu"] = report["cpu_seconds"]
        if report["accepted"] is True:
            require((report["code"], report["states"], report["joint_states"]) ==
                    (code, row["states"], row["joint"]), "wrong proof dimensions")
            require(all(set(report["axioms"][name]) <= kernel._AXIOMS for name in THEOREMS),
                    "unapproved axioms")
            row["accepted"] = True
    require(not proofs, "unexpected verification result")
    return rows


def trial(method, seed, rows):
    origins = []
    policy = query_order(method, [r["spec"] for r in rows], seed, origins)
    path, solve, check, score = [], 0.0, 0.0, None
    for _ in range(BUDGET):
        i = policy.send(score)
        path.append(i)
        r = rows[i]
        solve += r["cpu"]
        check += r["check_cpu"]
        score = r.get("slack", inf)
        if r["accepted"]:
            break
    return dict(seed=seed, path=path, origin=origins[-1], winner=i if r["accepted"] else None,
                lp_cpu=round(solve, 6), check_cpu=round(check, 6))


def summary(runs):
    hits = [r for r in runs if r["winner"] is not None]
    return dict(runs=len(runs),
                hits={str(b): sum(len(r["path"]) <= b for r in hits) for b in (8, 16, 32, 64)},
                first_median_hits=median(len(r["path"]) for r in hits) if hits else None,
                mean_spent=round(mean(len(r["path"]) for r in runs), 3),
                mean_lp_cpu=round(mean(r["lp_cpu"] for r in runs), 4),
                mean_check_cpu=round(mean(r["check_cpu"] for r in runs), 4),
                winning_origins=dict(Counter(r["origin"] for r in hits)),
                distinct_proofs=len({r["winner"] for r in hits}))


def neighborhoods(rows):
    """Post-hoc diagnostic. These labels are never available to the policies."""
    targets = [genes(r["spec"]) for r in rows if r["accepted"]]
    counts = {}
    for row in rows:
        if row["accepted"] or row["status"] != "positive":
            continue
        key = "below_one" if row["slack"] < 1 else "one_or_more"
        group = counts.setdefault(key, [0, 0])
        g = genes(row["spec"])
        group[0] += int(any(distance(g, t) == 1 for t in targets))
        group[1] += 1
    return counts


def compare(rows):
    runs = {"enumerate": [trial("enumerate", None, rows)]}
    for method in ("random", "evolution"):
        runs[method] = [trial(method, seed, rows) for seed in range(PAIRS)]
    paired = Counter()
    for r, e in zip(runs["random"], runs["evolution"]):
        require(r["path"][:POPULATION] == e["path"][:POPULATION], "unpaired seeds")
        rt = len(r["path"]) if r["winner"] is not None else inf
        et = len(e["path"]) if e["winner"] is not None else inf
        paired["both_miss" if rt == et == inf else "tie" if rt == et else
               "random_first" if rt < et else "evolution_first"] += 1
    hits = [i for i, r in enumerate(rows) if r["accepted"]]
    first = hits[0] if hits else len(rows)-1
    n, k = len(rows), len(hits)
    report = dict(readers=n, proofs=k,
                  random_hit_probability=round(1-comb(n-k, BUDGET)/comb(n, BUDGET), 6),
                  enumeration_first=first+1 if hits else None,
                  enumeration_lp_cpu=round(sum(r["cpu"] for r in rows[:first+1]), 6),
                  enumeration_check_cpu=round(sum(r["check_cpu"] for r in rows[:first+1]), 6),
                  neighbors_over_total=neighborhoods(rows),
                  paired=dict(paired), methods={m: summary(rs) for m, rs in runs.items()})
    return dict(summary=report, trials=runs)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    parser.add_argument("--check", action="store_true", help="compare against saved replay")
    args = parser.parse_args()
    for code in CODES:
        result = compare(load(args.folder, code))
        print(code, json.dumps(result["summary"], indent=2))
        dest = args.folder / f"trials-{code}.json"
        if args.check:
            require(json.loads(dest.read_text()) == result, "replay mismatch")
        else:
            dest.write_text(json.dumps(result, separators=(",", ":"))+"\n")


if __name__ == "__main__":
    main()
