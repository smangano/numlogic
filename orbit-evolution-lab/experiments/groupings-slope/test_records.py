"""Regression tests for the locked measurements and independent verifiers."""
import ctypes as ct
from hashlib import sha256
import json
from pathlib import Path
import tempfile
import unittest

import audit
import beam_audit
import replay
import summarize
import witnesses


HERE = Path(__file__).resolve().parent


def saved(name):
    return json.loads((HERE/"verified"/name).read_bytes())


class Results(unittest.TestCase):
    def test_logs(self):
        runs = summarize.runs()
        stats = summarize.summary(runs)
        self.assertEqual(stats,json.loads((HERE/"summary.json").read_bytes()))
        self.assertEqual(stats["nextStates"],1354627)
        self.assertEqual([v["maxStates"] for v in stats["beams"]],[1024,1644])
        self.assertEqual([v["rate"] for v in stats["cycle"]],["1"]*2+["1/4"]*28)
        self.assertEqual(stats["cycle"][-1]["states"],902390)
        self.assertEqual(stats["cycle"][2]["states"],19)
        for name,r in runs.items():
            result = saved(name+"-check.json")
            self.assertEqual(result["counts"]["cycles"],sum(a[3]=="ok" for a in r["log"]))
            self.assertEqual(result["counts"]["minimal"],sum(a[3]!="empty" for a in r["log"]))
            self.assertIsNone(r["first"])
            if name!="cycle":
                decision = saved("decisions.json")[name]
                self.assertEqual(decision["best"],r["best"])
                self.assertEqual(decision["attempts"],100000)
                self.assertGreater(decision["unprocessed"],0)

    def test_cycle(self):
        r = audit.read(HERE/"locked","cycle")
        reps, graphs = saved("reps.json"),saved("graphs.json")
        witnesses.verify(r,reps,graphs)
        graphs[-1]["cycle"][0][4] += 1
        with self.assertRaises(ValueError):
            witnesses.verify(r,reps,graphs)

    def test_hashes(self):
        from pack import bundle
        with tempfile.TemporaryDirectory() as d:
            dest=Path(d)/"export"
            bundle(dest)
            hashes=json.loads((HERE/"freeze.json").read_bytes())["hashes"]
            for f in dest.iterdir():
                self.assertEqual(sha256(f.read_bytes()).hexdigest(),hashes[f.name])


class Verifiers(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        work = tempfile.TemporaryDirectory()
        cls.addClassCleanup(work.cleanup)
        path = Path(work.name)/"checks.so"
        audit.build(path)
        cls.lib=ct.CDLL(str(path))

    def test_minimal(self):
        from itertools import product
        # All two-state binary Moore machines with two possible labels.
        for a,b,u,c,d,v in product(range(2),repeat=6):
            table = (ct.c_int*6)(a,b,u,c,d,v)
            self.assertEqual(self.lib.minimal(2,table),int((a or b) and u!=v))

    def test_controls(self):
        for name in ("beam","wide","cycle"):
            r = audit.read(HERE/"control",name)
            result = audit.check(self.lib,r)
            self.assertEqual(result["counts"]["cycles"],result["counts"]["ok"])
            if name!="cycle":
                beam_audit.audit(r)
            for at,row in enumerate(r["log"],1):
                if row[3]=="ok":
                    replay.replay(r,at)
            r["log"][0][13]=[]
            with self.assertRaises(ValueError):
                audit.check(self.lib,r)


if __name__=="__main__":
    unittest.main()
