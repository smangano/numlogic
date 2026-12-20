"""Direct mathematical checks on a portable M07 record, without the M05 inputs."""

from copy import deepcopy
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

from orbitlab import Rule, describe_pair
from orbitlab.check_witness import check
from orbitlab.explanations import HISTORY, explain, verify


class PortableWitnessTests(unittest.TestCase):
    def test_bundle_works_with_only_python_and_the_export(self):
        with TemporaryDirectory() as tmp:
            folder = Path(tmp) / "standalone report"
            subprocess.run([sys.executable, "-B", "-m", "orbitlab", "explain", "--pair", "15043",
                            "--output", folder], cwd=HISTORY.parents[1], check=True, timeout=30)
            path = folder / "witness.json"

            def run():
                return subprocess.run([sys.executable, "-I", "-S", "check_witness.py", path.name],
                                      cwd=folder, capture_output=True, encoding="utf-8", timeout=30)

            result = run()
            self.assertEqual(result.returncode, 0, result.stderr)
            summary = json.loads(result.stdout)
            self.assertIs(summary["verified"], True)
            self.assertEqual(summary["scope"], "mathematical_claims")
            doc = json.loads(path.read_text(encoding="utf-8"))
            doc["traces"][0]["cycle"]["period"] = 4
            for content in (json.dumps(doc), "{"):
                path.write_text(content, encoding="utf-8")
                failed = run()
                self.assertEqual(failed.returncode, 2)
                self.assertNotIn("Traceback", failed.stderr)

    def test_all_retained_pairs_and_scoped_growth_checks(self):
        rows = json.loads(HISTORY.read_text(encoding="utf-8"))["rows"]
        self.assertEqual(len(rows), 82)
        certificates = {3729: ["checked_doubling"], 3533: ["checked_blocks"]}
        for row in rows:
            with self.subTest(number=row["number"]):
                doc = explain(row["number"])
                result = check(doc)
                self.assertIs(result["verified"], True)
                self.assertEqual(result["traces"], len(doc["traces"]))
                self.assertEqual(result["growth_checks"], certificates.get(row["number"], []))

    def test_equivalent_trees_pass_without_historical_identity(self):
        doc = explain(15043)
        # In both even branches replace x+x by x<<1 and derive the edit again.
        rules = []
        for side in ("parent", "child"):
            rule = doc["pair"][side]
            rule["expr"][2][2][2] = ["shl", "x", 1]
            rules.append(Rule(rule["name"], rule["expr"]))
        doc["pair"] = describe_pair(*rules)
        self.assertTrue(check(doc)["verified"])
        with self.assertRaises(ValueError):
            verify(doc)
        # A coherent, valid edit still needs to reproduce the recorded claims.
        doc["pair"] = describe_pair(Rule(rules[0].name, ["shr", "x", 5]),
                                    Rule(rules[1].name, ["shr", "x", 6]))
        with self.assertRaises(ValueError):
            check(doc)

    def test_reject_a_later_return_and_an_unreported_miss(self):
        # Every transition still agrees, but the first return was at tick 8.
        doc = explain(15043)
        trace = doc["traces"][0]
        trace["states"] += [dict(s, tick=s["tick"] + 8) for s in trace["states"][1:]]
        trace["cycle"]["period"] = trace["ticks"] = 16
        with self.assertRaises(ValueError):
            check(doc)
        # Removing both traces of 4009 leaves no visible contradiction at D64.
        doc = explain(16813)
        doc["sweeps"][1]["child"] = None
        del doc["traces"][2:]
        with self.assertRaises(ValueError):
            check(doc)

    def test_reject_false_claims_even_when_encodings_agree(self):
        for number, path, changes in [
            (15043, ("pair", "edit"), {"after": 7}),
            (15043, ("pair", "parent", "expr", 1), {2: True}),
            (15043, ("traces", 0, "cycle"), {"entry_tick": False}),
            (15043, ("traces", 0, "states", 8), {"value": "1467", "binary": format(1467, "b")}),
            (15043, ("traces", 0, "states", 7), {"binary": "0"}),
            (5638, ("traces", 0), {"ticks": 85, "answer": "yes"}),
            (3729, ("traces", 1, "states", 10), {"value": str(505 << 64), "binary": format(505 << 64, "b")}),
        ]:
            with self.subTest(number=number, path=path):
                doc = explain(number)
                target = doc
                for key in path:
                    target = target[key]
                for key, value in changes.items():
                    target[key] = value
                with self.assertRaises(ValueError):
                    check(doc)

    def test_growth_support_is_optional_and_bound_to_the_rule_and_seed(self):
        for number in (3533, 3729):
            doc = explain(number)
            self.assertEqual(check(explain(number, include_proof=False))["growth_checks"], [])
            for field in ("source", "checker"):
                altered = deepcopy(doc)
                altered["traces"][1]["proof"][field] = "unrecognized"
                with self.subTest(number=number, field=field), self.assertRaises(ValueError):
                    check(altered)
            doc["traces"][0]["proof"] = doc["traces"][1]["proof"]
            with self.assertRaises(ValueError):
                check(doc)

    def test_legacy_written_argument_is_checked_directly(self):
        doc = explain(3533)
        doc["proposal"] += 1
        doc["replay"] = "older replay instructions"
        doc["traces"][1]["proof"].update(kind="written_blocks", checker=None,
                                        argument=["Earlier wording of the 3533 induction."])
        self.assertEqual(check(doc)["growth_checks"], ["checked_blocks"])
        with self.assertRaises(ValueError):
            verify(doc)
