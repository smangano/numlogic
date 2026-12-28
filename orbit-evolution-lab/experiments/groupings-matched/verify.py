"""Rebuild and certify the first and smallest hits plus the direct construction."""

import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys
from types import SimpleNamespace

from matched import ATTEMPTS, CUTS, LIMIT, RUNS, unpack
from evaluate import CAP, WORD, paired, excludes
import direct
from oel.grouping_graph import score, verify, admits
from oel.grouping_product import certify, product
from oel.grouping_reader import Moore, normalize
from oel.grouping_search import observation

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "groupings-1494"))
from prove import prove


def check(reader):
    raw = Moore(0, reader.step, tuple(-1 if g is None else g for g in reader.label))
    if normalize(observation(1494), raw, limit=LIMIT) != reader:
        raise ValueError("unnormalized reader")
    graph = product(1494, reader, limit=LIMIT)
    if admits(reader.moves, graph.edges, WORD) or not excludes(reader.moves, graph.edges):
        raise ValueError("claimed hit has a path")
    pairs, cuts = certify(1494, reader, graph.witnesses, limit=CUTS)
    proof = score(reader.moves, graph.edges)
    verify(reader.moves, graph.edges, proof)
    return SimpleNamespace(graph=graph, pairs=pairs, cuts=cuts, proof=proof)


def combine(audit, native):
    if not audit == native:
        raise ValueError("independent evaluations disagree")
    if (audit["code"], audit["budget"]) != (1494, ATTEMPTS):
        raise ValueError("wrong task")
    manifest = json.loads((HERE/"locked/manifest.json").read_bytes())
    hashes = {row["name"]:row["sha256"] for row in manifest["runs"]}
    best = direct.best()
    records = {"direct": (check(best), [WORD])}
    if direct.reference() != best:
        records["reference"] = (check(direct.reference()), [WORD])
    output = dict(audit, word=list(WORD), cap=CAP, paired=paired(audit["runs"]),
                  direct=dict(states=best.states, reference=direct.reference().states))
    for row in output["runs"]:
        if not row["hits"]:
            continue
        name = f'{row["arm"]}-{row["seed"]}'
        data = gzip.decompress((HERE / "locked" / (name+".json.gz")).read_bytes())
        if sha256(data).hexdigest() != hashes[name]:
            raise ValueError("changed run")
        log = json.loads(data)["log"]
        if (row["first"] != min(row["hits"]) or (row["smallest"], row["smallest_at"]) !=
                min((log[i-1][5], i) for i in row["hits"])):
            raise ValueError("inconsistent selection")
        for field in ("first", "smallest_at"):
            at = row[field]
            entry = log[at-1]
            reader = unpack(entry[-1])
            if entry[3] != "admitted" or reader.states != entry[5] or reader.states > CAP:
                raise ValueError("invalid reader")
            records[f"{name}-{field}"] = (check(reader), [WORD])
    return output, records


def save(path, value):
    with path.open("x") as f:
        json.dump(value, f, sort_keys=True, indent=2)
        f.write("\n")


if __name__ == "__main__":
    a, b, dest = map(Path, sys.argv[1:])
    summary, finalists = combine(json.loads(a.read_bytes()), json.loads(b.read_bytes()))
    print(summary["paired"], len(finalists), "proof slots", flush=True)
    dest.mkdir()
    replay = prove(1494, finalists, dest, 1800)
    save(dest/"replay.json", replay)
    if not replay["complete"]:
        raise RuntimeError(replay.get("error"))
    save(dest/"summary.json", summary)
    print(len(replay["certificates"]), "distinct proofs checked")
