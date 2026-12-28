"""Export the verified finalists' move graphs for the notebook. No new search."""

import json
from pathlib import Path
from check import Audit, require, unpack
from oel.grouping_product import product
from stats import checked_shape, route

HERE = Path(__file__).resolve().parent


def view(root):
    reader = Audit(root/"locked")
    report = json.loads((root/"verified/comparison.json").read_bytes())
    path = json.loads((root/"verified/paths.json").read_bytes())
    case = next(x for x in report["comparisons"] if x["key"] == path["key"])
    require(case["forward"]["word"] == path["word"], "witness mismatch")
    graphs, ancestry = {}, {}
    stats = json.loads((root/"stats.json").read_bytes())
    for name in reader.digests:
        run = reader.read(name)
        if run["arm"] == "structure":
            admitted = {i: dict(at=i, kind=row[0], parents=row[1], states=row[5])
                        for i, row in enumerate(run["log"], 1) if row[3] == "admitted"}
        for cap, winner in run["winners"].items():
            ref = report["champions"][name+"-"+cap]
            uid = winner["sha256"]
            require(ref["id"] == uid and ref["attempt"] == winner["at"], "winner mismatch")
            if run["arm"] == "structure":
                lineage = [node.copy() for node in route(winner["at"], admitted)]
                require(lineage == stats["runs"][name]["winners"][cap]["route"], "lineage mismatch")
                for node in lineage:
                    data = run["log"][node["at"]-1][6]
                    node.update(rate=data["rate"], K=data["K"], A=data["A"],
                                missing=str(data["missing"]), shape=checked_shape(unpack(data)))
                ancestry[name+"-"+cap] = lineage
            if uid not in graphs:
                joint = unpack(run["log"][winner["at"]-1][-1])
                graph = product(reader.code, joint)
                require(len(graph.edges) == ref["edges"], "edge count mismatch")
                graphs[uid] = dict(moves=joint.moves, edges=graph.edges)
    return dict(word=path["word"], graphs=graphs, key=case["key"], ancestry=ancestry)


if __name__ == "__main__":
    print(json.dumps(view(HERE), sort_keys=True, separators=(",", ":")))
