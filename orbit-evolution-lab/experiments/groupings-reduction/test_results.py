"""Integrity and correctness tests for the recorded reduction experiment."""

from collections import Counter
from dataclasses import asdict
from hashlib import sha256
import json
from pathlib import Path
import unittest

import verify
import walk_view
from oel.grouping_replay import emit_proof
from oel.grouping_product import product
from search import CODE, WORD, fingerprint

ROOT = Path(__file__).resolve().parent


def saved(name):
    return json.loads((ROOT/"verified"/name).read_bytes())


class RecordedSearch(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.summary, cls.readers = verify.audit(ROOT/"start.json", ROOT/"locked")

    def test_totals(self):
        self.assertEqual(self.summary, saved("summary.json"))
        self.assertEqual(self.summary["attempts"], 4_068_640)
        runs = self.summary["runs"]
        self.assertEqual(Counter(r["states"] for r in runs if r["arm"] == "walk"),
                         Counter({14:12, 22:3, 38:1}))
        self.assertEqual({r["states"] for r in runs if r["arm"] != "walk"}, {66})
        self.assertEqual({r["best"] for r in runs if r["states"] == 14},
                         {fingerprint(self.readers["reference-walk"])})
        self.assertEqual(json.loads(json.dumps({k:asdict(v) for k,v in self.readers.items()})),
                         saved("readers.json"))
        self.assertEqual(walk_view.timeline(), saved("view.json"))

    def test_direct_start(self):
        starts = json.loads((ROOT/"start.json").read_bytes())
        self.assertEqual(starts["beam_winners"], [90])
        self.assertEqual(starts["splits"][89]["sha256"], fingerprint(self.readers["reference"]))
        self.assertFalse(any("exact" in r for r in starts["splits"]))

    def test_witness(self):
        reader = self.readers["reference-walk"]
        self.assertEqual((reader.states, len(reader.moves)), (14, 8))
        edges = product(CODE, reader).edges
        self.assertEqual(len(edges), 17)
        current = set(range(len(reader.moves)))
        counts = [len(current)]
        for m in WORD:
            current = {j for i,j in edges if i in current and reader.moves[i] == m}
            counts.append(len(current))
        self.assertEqual(counts, [8,4,6,5,3,2,0])

    def test_certificate_sources(self):
        report = saved("replay.json")
        self.assertTrue(report["complete"])
        self.assertEqual(sorted(k for c in report["certificates"] for k in c["keys"]),
                         sorted(self.readers))
        for c in report["certificates"]:
            self.assertTrue(c["checked"])
            src = (ROOT/"verified"/(c["module"]+".lean")).read_bytes()
            self.assertEqual(sha256(src).hexdigest(), c["sha256"])
            for key in c["keys"]:
                self.assertEqual(src, emit_proof(CODE, verify.submitted(self.readers[key]),
                                                 [WORD]).encode())
