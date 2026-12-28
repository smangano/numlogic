"""Validate the exact accepted paths, summarize schedules and replay Lean proofs."""

from dataclasses import asdict
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys
from types import SimpleNamespace

import prepare
import replay
from search import BATCH, CODE, CUTS, JOBS, LIMIT, WALK, WORD, fingerprint, unpack
from oel.grouping_graph import admits, score, verify
from oel.grouping_product import certify, product

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/"groupings-1494"))
from prove import prove


def submitted(joint):
    g = product(CODE, joint, limit=LIMIT)
    if admits(joint.moves, g.edges, WORD):
        raise ValueError("path survives")
    pairs, cuts = certify(CODE, joint, g.witnesses, limit=CUTS)
    proof = score(joint.moves, g.edges)
    verify(joint.moves, g.edges, proof)
    return SimpleNamespace(graph=g, pairs=pairs, cuts=cuts, proof=proof)


def audit(source, directory):
    raw = source.read_bytes()
    setup = json.loads(raw)
    code, word = setup["code"], setup["word"]
    target = code == CODE
    if (code, tuple(word)) not in ((CODE, WORD), (21566, (1,)*6)):
        raise ValueError("unknown input")
    manifest = json.loads((directory/"manifest.json").read_bytes())
    if sha256(raw).hexdigest() != manifest["inputs"] or code != manifest["code"]:
        raise ValueError("inconsistent input")
    if target:
        frozen = json.loads((HERE/"freeze.json").read_bytes())
        if frozen["runtime"] != manifest["runtime"]:
            raise ValueError("runtime mismatch")
        for name, h in frozen["files"].items():
            if sha256((HERE/name).read_bytes()).hexdigest() != h:
                raise ValueError("frozen file changed")
    tasks = [(k, arm, seed) for k in sorted(setup["starts"]) for arm, seed in JOBS]
    if len(manifest["runs"]) != len(tasks):
        raise ValueError("job count mismatch")
    starts = {k: unpack(d) for k, d in setup["starts"].items()}
    bests = {}
    runs = []
    for (key, arm, seed), entry in zip(tasks, manifest["runs"]):
        name = f"{key}-{arm}-{seed}"
        data = gzip.decompress((directory/(name+".json.gz")).read_bytes())
        if entry["name"] != name or sha256(data).hexdigest() != entry["sha256"]:
            raise ValueError("wrong name or digest")
        log = json.loads(data)
        start = starts[key]
        if ((log["code"], log["word"], log["arm"], log["seed"], log["start"])
                != (code, word, arm, seed, fingerprint(start))
                or log["source"] != manifest["runtime"]["sha256"]["source.json"]):
            raise ValueError("bad log header")
        count = 0
        sizes = {fingerprint(start): start.states}
        rounds = log["rounds"]
        for i, row in enumerate(rounds):
            m = sizes[row["parent"]]
            expected = BATCH if arm == "walk" else m*(m-1)*(1 if arm == "merge" else 3)
            actual = sum(row["counts"].values())
            if (expected != actual or row["kind"] != ("walk" if arm == "walk" else "greedy")
                    or (arm != "walk" and (row["restart"] or
                                           (row["ops"] is None) != (i == len(rounds)-1)))
                    or (arm == "merge" and row["ops"] and row["ops"][0][1] != 2)):
                raise ValueError(f"bad sweep {name}-{i}")
            if row["child"] is not None:
                sizes[row["child"]] = row["size"]
            count += actual
        if (not rounds or count != log["attempts"] or count != entry["attempts"] or
                (arm == "walk" and count != (WALK if target else 2000))):
            raise ValueError("incomplete schedule")
        best = replay.replay(code, word, start, log)
        if best.states != log["states"]:
            raise ValueError("bad recorded cost")
        group = f"{key}-{arm}"
        if group not in bests or best.states < bests[group][0].states:
            bests[group] = best, name
        runs.append(dict(name=name, start=key, arm=arm, seed=seed, proposals=count,
                         cpu=log["cpu"], states=best.states, best=log["best"],
                         selected=sum(r["ops"] is not None for r in rounds)))
    readers = {**starts, **{k:v[0] for k,v in bests.items()}}
    summary = dict(code=code, word=word, runs=runs, attempts=sum(r["proposals"] for r in runs),
                   cpu=sum(r["cpu"] for r in runs), elapsed=manifest["elapsed"],
                   best_runs={k:v[1] for k,v in bests.items()},
                   costs={k:r.states for k,r in readers.items()})
    return summary, readers


def validate(directory):
    summary, readers = audit(HERE/"start.json", HERE/"locked")
    records = {k:(submitted(reader), [WORD]) for k,reader in readers.items()}
    directory.mkdir()
    print(summary["costs"], flush=True)
    certs = prove(CODE, records, directory, 1800)
    prepare.save(directory/"replay.json", certs)
    if not certs["complete"]:
        raise RuntimeError(certs["error"])
    prepare.save(directory/"summary.json", summary)
    prepare.save(directory/"readers.json", {k:asdict(v) for k,v in readers.items()})
    print("Verified", len(certs["certificates"]), "distinct certificates")


if __name__ == "__main__":
    validate(Path(sys.argv[1]))
