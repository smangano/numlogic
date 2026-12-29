"""Integration tests on synthetic tables, without opening either prediction list."""
from collections import Counter, defaultdict
import importlib.util
import json
import tempfile
from pathlib import Path
import unittest

import custodian
import diagnostic as d
import probes
import syntax

# The M12 script shares this basename. Import the D1 controls by their
# exact path regardless of which test module loaded the OEL library first.
spec = importlib.util.spec_from_file_location("d1_controls", d.HERE/"calibrate.py")
calibrate = importlib.util.module_from_spec(spec)
spec.loader.exec_module(calibrate)

HALF = [[0, 0], [0, 1]] * 3
OTHER = [[1, 1], [2, 1], [2, 1], [0, 0], [2, 0], [1, 1]]


class DiagnosticTests(unittest.TestCase):
    def test_injections(self):
        self.assertEqual(calibrate.starts()["at_zero"][14031], 1)
        self.assertEqual(calibrate.injections()["checker"]["verified"], 3)

    def test_metered_phases(self):
        with tempfile.TemporaryDirectory() as td:
            out = Path(td) / "demo"
            summary = d.run(out, [HALF, OTHER], lambda: lambda claim: None, "control",
                            budgets=(60, 30, 30), cap=9)
            self.assertTrue(json.loads((out/"receipt.json").read_bytes())["valid"])
            for entry in summary["phases"]:
                self.assertEqual(d.digest(out/(entry["phase"]+".jsonl.gz")), entry["sha256"])
            self.assertIsNone(summary["stop"])
            raw = summary["overall"]["raw"]
            self.assertEqual(raw, sum(sum(syntax.census(2)[s][:10]) for s in "SPT"))
            with self.assertRaises(FileExistsError):
                d.run(out, [], lambda: None, "control")
            fit = iter(d.lines(out/"fit.jsonl.gz"))
            originals = {}
            for i, (cost, claim) in enumerate(syntax.generate(2, d.SEEDS["syntax"], 9), 1):
                self.assertEqual(next(fit), [i, cost, list(claim)])
                n, event, data = next(fit)
                self.assertEqual(i, n)
                key = syntax.canonical(claim)
                if key in originals:
                    self.assertEqual((event, data), ("alias", originals[key]))
                else:
                    originals[key] = i
            self.assertIsNone(next(fit, None))
            self.assertEqual(len(originals), summary["overall"]["distinct"])
            self.assertEqual(summary["through"], 9)
            self.assertGreater(summary["overall"]["universal"], 0)

    def test_membership_and_stop(self):
        claim = ("S", 0, -1, "-", "<=", "wA1x", "wA0x")
        tables = [HALF, OTHER]
        with tempfile.TemporaryDirectory() as td:
            path = Path(td)
            blob = dict(date="control", nonce="injected", predictions=[
                dict(example="control", templates=["S - = vA0x vA1x any"])])
            d.dump(path/"codex.json", blob)
            seal = dict(count=1, sha256=d.digest(path/"codex.json"))
            missing = custodian.stop_service(path, {"codex":seal})
            self.assertIsNone(missing((*claim[:4], "=", "vA1x", "vA0x")))
            self.assertEqual(missing(claim), "await_private_check")
            d.dump(path/"claude.json", blob)
            service = custodian.stop_service(path, {"codex":seal,"claude":seal})
            self.assertEqual(service(claim), "independent_review")
            pool = probes.Pool(tables, 3)
            log = d.Journal(path/"events.gz")
            paused = d.checking(pool, log, defaultdict(Counter), [(8, 9, claim)], tables,
                                float("inf"), service)
            log.close()
            self.assertEqual(paused, ("independent_review", 8))
            self.assertEqual([e[1] for e in d.lines(path/"events.gz")],
                             ["scope", "universal", "contrast", "pause"])
            with self.assertRaises(ValueError):
                custodian.predictions(path/"codex.json", dict(count=1, sha256="0"*64))

    def test_budget_and_denominators(self):
        self.assertIsNone(d.coverage({})["lower"])
        row = Counter(challenge_passed=4, available=2, unsupported=1)
        self.assertEqual(d.coverage(row), dict(S=4, U=1, available=2, unknown=1,
                                               lower=.25, upper=.5))
        self.assertEqual(d.disposition(dict(failures=2, complete=False, replayed=True)),
                         "partial_failure")
        self.assertEqual(d.fitting(None, None, {}, [HALF], 0), [])

    def test_contrast_relabel(self):
        self.assertEqual(list(d.alternatives(range(3),
            ("T", 1, 2, "-", "<", "vA1x", "vB2x"))),
            [("T", 0, 2, "-", "<", "vA1x", "vB2x"),
             ("T", 0, 1, "-", "<", "vB1x", "vA2x")])


if __name__ == "__main__":
    unittest.main()
