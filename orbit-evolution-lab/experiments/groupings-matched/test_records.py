"""Check the archived run counts and reconstruct all submitted Lean sources."""

import gzip
from hashlib import sha256
import json
from pathlib import Path
import unittest

import matched
from evaluate import CAP, WORD, paired
from verify import combine
from oel.grouping_replay import emit_proof
from oel.grouping_search import signature

ROOT = Path(__file__).resolve().parent


def load(path):
    return json.loads((ROOT/path).read_bytes())


class SavedReplication(unittest.TestCase):
    def test_frozen(self):
        frozen = load("freeze.json")
        for name, expected in frozen["files"].items():
            self.assertEqual(sha256((ROOT/name).read_bytes()).hexdigest(), expected)
        manifest = load("locked/manifest.json")
        self.assertEqual(manifest["runtime"], frozen["runtime"])
        self.assertEqual(manifest["budget"], 20000)
        names = [f"{a}-{s}" for a, s in matched.RUNS]
        self.assertEqual([r["name"] for r in manifest["runs"]], names)
        self.assertEqual(sorted(load("locked/prefixes.json")["hashes"]), sorted(names))
        for r in manifest["runs"]:
            self.assertEqual((r["attempts"], r["stop"]), (20000, "attempts"))
            h = sha256()
            with gzip.open(ROOT/"locked"/(r["name"]+".json.gz")) as f:
                for chunk in iter(lambda: f.read(1 << 18), b""):
                    h.update(chunk)
            self.assertEqual(h.hexdigest(), r["sha256"])

    def test_endpoint(self):
        s = load("summary.json")
        self.assertEqual((s["code"], s["cap"], s["word"]), (1494, CAP, list(WORD)))
        self.assertEqual(paired(s["runs"]), s["paired"])
        self.assertEqual(s["paired"], dict(score_only=1, coin_only=1, both=0,
                                           neither=14, p_num=3, p_den=4))
        self.assertEqual(sum(r["tested"] for r in s["runs"]), 197519)
        self.assertEqual([(r["arm"], r["seed"], r["hits"], r["smallest"])
                          for r in s["runs"] if r["hits"]],
                         [("coin", 17, [11983], 27), ("score", 19, [18893], 42)])

    def test_direct_record(self):
        raw = (ROOT / "direct/result.json").read_bytes()
        self.assertEqual(sha256(raw).hexdigest(), load("direct/timing.json")["sha256"])
        d = json.loads(raw)
        log = d["log"]
        self.assertEqual(len(log), 170)
        ref = [log[k-1]["sha256"] for k in d["reference"]["lineage"]]
        beam, = d["beam_hits"]
        history = []
        while beam:
            history.append(log[beam-1]["sha256"])
            beam = log[beam-1]["parent"]
        self.assertEqual(ref, history[::-1])
        self.assertEqual(min(r["states"] for r in log if r.get("paths") == 0), 66)
        merges = [r for r in log if r["kind"] == "merge"]
        self.assertEqual(len(merges), 12)
        self.assertTrue(all(r["paths"] > 0 for r in merges))

    def test_rebuild_submissions(self):
        # Integrity check only. The separate native and Python audits verify all hits.
        s = load("summary.json")
        header = {k: s[k] for k in ("runs", "code", "budget")}
        rebuilt, entries = combine(header, header)
        self.assertEqual(rebuilt, s)
        proof = load("verified/replay.json")
        self.assertTrue(proof["complete"])
        self.assertEqual(sorted(k for c in proof["certificates"] for k in c["keys"]),
                         sorted(entries))
        for cert in proof["certificates"]:
            self.assertTrue(cert["checked"])
            src = (ROOT/"verified"/(cert["module"]+".lean")).read_bytes()
            self.assertEqual(cert["sha256"], sha256(src).hexdigest())
            for key in cert["keys"]:
                result, words = entries[key]
                self.assertEqual(emit_proof(1494, result, words).encode(), src)
                if key != "direct":
                    self.assertEqual(signature(result.graph.joint.moves, result.graph.edges)[0], 418)
