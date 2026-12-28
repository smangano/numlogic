"""Fast consistency checks on the expanded run. No proposals or benchmark access."""

from hashlib import sha256
import json
from pathlib import Path
import unittest

from check import Audit, unpack
from stats import checked_shape
from oel.grouping_replay import emit_proof


HERE = Path(__file__).resolve().parent
VERIFIED = HERE / "verified"


def load(name):
    return json.loads((VERIFIED / name).read_bytes())


class ExpandedResults(unittest.TestCase):
    def test_locked_inputs_and_champions(self):
        freeze = json.loads((HERE / "freeze.json").read_bytes())
        for name, digest in freeze["files"].items():
            self.assertEqual(sha256((HERE / name).read_bytes()).hexdigest(), digest)
        manifest = (HERE / "locked/manifest.json").read_bytes()
        report = load("comparison.json")
        self.assertEqual(report["manifest_sha256"], sha256(manifest).hexdigest())
        runs = json.loads(manifest)["runs"]
        self.assertEqual(sum(r["attempts"] for r in runs), 660009)
        stats = json.loads((HERE / "stats.json").read_bytes())["runs"]
        graphs = load("graphs.json")["graphs"]
        self.assertEqual(set(graphs), {w["id"] for w in report["champions"].values()})
        for r in runs:
            for cap, w in r["winners"].items():
                summary = stats[r["name"]]["winners"][cap]
                result = report["champions"][r["name"]+"-"+cap]
                self.assertEqual((summary["sha256"], summary["at"]), (w["sha256"], w["at"]))
                self.assertEqual((result["id"], result["attempt"]), (w["sha256"], w["at"]))
                self.assertEqual((result["rate"], result["total"]), (summary["rho"], summary["memory"]))

    def test_replay_records(self):
        first, resumed = load("replay.json"), load("resume.json")
        digest = sha256((VERIFIED / "replay.json").read_bytes()).hexdigest()
        self.assertEqual(resumed["original_sha256"], digest)
        self.assertTrue(resumed["complete"])
        self.assertLess(first["cpu_seconds"] + resumed["cpu_seconds"], first["budget_seconds"])
        self.assertEqual(resumed["eligible_after_replay"], ["structure-2-64"])
        checked = set()
        for log in (first, resumed):
            for cmd in log["commands"]:
                if cmd["command"][0] == "leanchecker" and cmd["returncode"] == 0:
                    checked.add(cmd["command"][-1])
        slots = []
        for c in first["certificates"]:
            name = c["module"]
            self.assertIn(name, checked)
            self.assertEqual(c["checked"], name not in resumed["checked"])
            self.assertEqual(sha256((VERIFIED / (name+".lean")).read_bytes()).hexdigest(), c["sha256"])
            slots.extend(c["keys"])
        self.assertEqual(sorted(slots), sorted(load("comparison.json")["champions"]))

    def test_regenerate_exclusion(self):
        audit = Audit(HERE / "locked")
        audit.check_run("structure", 2)
        path = load("paths.json")
        result = audit.results[audit.winners[path["key"]]]
        self.assertEqual(result.graph.joint.states, 29)
        lineage = load("graphs.json")["ancestry"][path["key"]]
        log = audit.read("structure-2")["log"]
        self.assertEqual([r["at"] for r in lineage[-3:]], [3444, 5438, 14281])
        self.assertEqual(len({r["missing"] for r in lineage[-3:]}), 1)
        self.assertEqual([r["shape"][-1] for r in lineage[-3:]], [63, 59, 59])
        for node in lineage:
            kind, parents, _, status, _, n, data = log[node["at"] - 1]
            self.assertEqual(status, "admitted")
            self.assertEqual((kind, parents, n), (node["kind"], node["parents"], node["states"]))
            self.assertEqual(list(checked_shape(unpack(data))), node["shape"])
            for k in ("rate", "K", "A", "missing"):
                self.assertEqual(str(data[k]), str(node[k]))
        entry, = [c for c in load("replay.json")["certificates"] if path["key"] in c["keys"]]
        self.assertTrue(entry["checked"])
        self.assertIn(path["word"], entry["words"])
        self.assertEqual(path["word"], [1, -2, -2, 1, 1, 1])
        self.assertEqual(entry["module"], "Proof013")
        source = emit_proof(audit.code, result, entry["words"]).encode()
        self.assertEqual(sha256(source).hexdigest(), entry["sha256"])
        self.assertEqual(source, (VERIFIED / "Proof013.lean").read_bytes())

    def test_six_moves(self):
        data = load("graphs.json")
        report = load("comparison.json")
        cases = [x for x in report["comparisons"] if x["forward"].get("archive_clear")]
        case, = cases
        self.assertEqual((case["key"], case["forward"]["word"]), (data["key"], data["word"]))
        self.assertEqual(case["forward"]["controls_checked"], 108167)
        self.assertEqual(case["reverse"]["status"], "absent")

        def counts(key):
            graph = data["graphs"][report["champions"][key]["id"]]
            possible = set(range(len(graph["moves"])))
            sizes = [len(possible)]
            for move in data["word"]:
                possible = {j for i, j in graph["edges"]
                            if i in possible and graph["moves"][i] == move}
                sizes.append(len(possible))
            return sizes

        self.assertEqual(counts(data["key"]), [13, 5, 7, 11, 4, 3, 0])
        for arm, n in (("uniform", 3), ("directed", 1)):
            self.assertEqual(counts(arm+"-0-64")[-1], n)
            for cap in ("128", "256"):
                self.assertEqual(counts(arm+"-0-"+cap)[-1], 0)
