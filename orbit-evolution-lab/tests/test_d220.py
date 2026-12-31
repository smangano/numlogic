"""Plan routing, trusted local facts and the public D2.20 proof."""

from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from oel import d216, d217, d217lang, d217lean, d220, d220controls, d220lean, d220search, weighted_kernel
from oel.d216controls import rows


LAB = Path(__file__).resolve().parents[1]
REPORT = LAB / "examples/d2/d220.json"
TASK = dict(goal="cycles", rows=rows(40338))
PLAN = d220controls.plan("counter")


class Routing(unittest.TestCase):
    def test_panel_and_fields(self):
        with patch.object(d220search, "search", side_effect=AssertionError):
            for task in (dict(TASK, goal="escape"), dict(goal="clock"),
                         dict(TASK, rows=rows(d216.SUCCESSOR))):
                self.assertEqual(d217._check(task, PLAN)["status"], "unsupported")
            self.assertEqual(d217._check(TASK, dict(PLAN, answer=905))["status"], "rejected")
        with self.assertRaises(ValueError):
            d220.submit(TASK, PLAN, [])
        with self.assertRaises(ValueError):
            d220.submit(TASK, dict(kind="proof"))

    def test_only_the_fitted_facts_are_visible(self):
        def compile_ref(name, kind):
            p = dict(kind="proof", defs=[], lemmas=[], proof=[["exact", name]])
            if kind:
                p["using"] = dict(PLAN, kind=kind)
            return d217lang.compile_proof(p, scanner=True, credit=True)
        for name in d220lean.names("counter"):
            self.assertIn("D220."+name, compile_ref(name, "counter")[-1]["lines"][0])
            with self.assertRaises(ValueError):
                compile_ref(name, None)
        for name in d220lean.COUNTER:
            with self.assertRaises(ValueError):
                compile_ref(name, "block")
        for name in ("correspondence", "completed40338", "checked", "D220.reader",
                     "cost", "locked", "SmallMachine40338.first_event"):
            with self.assertRaises(ValueError):
                compile_ref(name, "counter")

    def test_changed_evidence_cannot_reach_renderer(self):
        packet = d220search.search(TASK["rows"], PLAN)["args"]
        for field in ("block", "credits", "step", "width", "syntax"):
            p = deepcopy(packet)
            if field == "block":
                p["blocks"][0]["map"][0][1] += 1
            elif field == "credits":
                p["counter"]["credits"][0][-1] = 0
            elif field == "step":
                p["counter"]["step"][0] = True
            elif field == "width":
                p["width"] = 3
            else:
                p["body"] = "invented"
            with self.assertRaises(ValueError):
                d220lean.source(TASK, PLAN, p)
        with self.assertRaises(ValueError):
            d220lean.source(TASK, dict(PLAN, pick=1), packet)
        with self.assertRaises(ValueError):
            d220lean.source(dict(TASK, rows=rows(315)), PLAN, packet)

    def test_kernel_refutes_corrupted_credits_and_prefix(self):
        packet = d220search.search(TASK["rows"], PLAN)["args"]
        text = d220lean.source(TASK, PLAN, packet)
        imports = [s for s in text.splitlines() if s.startswith(b"import ")]
        self.assertEqual(imports, [b"import D216Task", b"import D220Block", b"import D220Counter"])
        with weighted_kernel._workspace() as (_, comp, replay):
            d217lean.prepare(TASK, None, None, comp, replay, credit=True)
            for module in ("D220Block", "D220Counter"):
                comp(module, (LAB/"lean"/(module+".lean")).read_bytes())
            # Simulate a bug beyond the Python validation boundary.
            wrong = deepcopy(packet["counter"])
            for row in wrong["credits"]:
                row[-1] = 0
            src = "import D216Task\nimport D220Counter\nnamespace D220\n" + "\n".join(
                d220lean._reader(wrong)) + "\nend D220\n"
            with self.assertRaisesRegex(RuntimeError, "decide.*(failed|proved that the proposition)"):
                comp("BadCredits", src.encode())
            src = """import D216Task
import D220Block
open SmallMachineSlow
example (z : Nat) : tick D216.code (8*z+1) = 4 * scan D216.code 0 z + 3 :=
  D220.tick_pack D216.valid 2 1 0 3 z (by decide +kernel)
"""
            with self.assertRaisesRegex(RuntimeError, "decide.*(failed|proved that the proposition)"):
                comp("BadPrefix", src.encode())

    def test_block_other_table_and_domain(self):
        plan = dict(PLAN, kind="block", pick=8)
        result = d220.submit(dict(TASK, rows=rows(25902)), plan)
        self.assertEqual(result["status"], "partial")
        self.assertFalse(result["coverage"])
        self.assertEqual(result["args"]["blocks"], [dict(length=2, map=[[3, 15]])])


class Archive(unittest.TestCase):
    def test_saved_results(self):
        data = json.loads(REPORT.read_bytes())
        self.assertEqual(data["format"], "oel.d220.search.v1")
        self.assertIn(sha256(REPORT.read_bytes()).hexdigest(), (LAB/"wolfram/D220Search.wl").read_text())
        cases = data["cases"]
        self.assertEqual(len(cases), 6)
        for name, payload in (("task", cases[0]["task"]), ("block", cases[0]["proposal"]),
                              ("counter", cases[1]["proposal"])):
            path = REPORT.parent/"d220-inputs"/(name+".json")
            self.assertEqual(json.loads(path.read_bytes()), payload)
        for saved, original in zip(cases, d220controls.examples()):
            key, _, task, p = original
            self.assertEqual(tuple(saved[k] for k in ("id", "label", "task", "proposal")), original)
            r = saved["result"]
            self.assertEqual(r["proposal_sha256"], sha256(d216._encode(p)).hexdigest())
            self.assertEqual(r["target_sha256"], sha256(d217lean.target(task).encode()).hexdigest())
            self.assertFalse(r["coverage"])
            fit = d220search.search(task["rows"], p.get("using", p))
            self.assertEqual(r["args"], fit["args"])
            if key == "proof":
                self.assertEqual(r["audit"]["plan"], "partial")
                self.assertEqual(r["args"], cases[1]["result"]["args"])
                self.assertEqual([o["claim"] for o in r["obligations"]], ["wait", "boundH"])
                self.assertTrue(all(o["status"] == "open" for o in r["obligations"]))
                self.assertEqual(r["trace"], d217lang.compile_proof(p, scanner=True, credit=True))
                self.assertEqual([row["name"] for row in r["deletions"]], [l["name"] for l in p["lemmas"]])
                self.assertEqual([row["status"] for row in r["deletions"]], ["breaks"] * 46)
                self.assertEqual(r["inductions"], ["runAdd", "zCopy", "entryEven", "stays", "runV", "runW", "close"])
                self.assertTrue({"pushV", "pushW", "DV", "DW", "drop", "close"} <= set(r["audit"]["dependencies"]))
            else:
                self.assertEqual(r["trace"], fit["trace"])
            self.assertEqual(r["status"], "miss" if key.startswith("no-") else "partial")

    def test_compare_and_protect_report(self):
        with TemporaryDirectory() as tmp, patch.object(d220, "controls", return_value=json.loads(REPORT.read_bytes())):
            path = Path(tmp)/"test.json"
            d220.run(write=path)
            self.assertEqual(path.read_bytes(), REPORT.read_bytes())
            with self.assertRaises(FileExistsError):
                d220.run(write=path)
            path.write_bytes(b"{}")
            with self.assertRaisesRegex(ValueError, "differs"):
                d220.run(check=path)
