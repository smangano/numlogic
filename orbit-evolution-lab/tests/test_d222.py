"""Keep the public task freeze, notebook and generated declarations in agreement."""
from copy import deepcopy
from hashlib import sha256
import json
import unittest
from unittest.mock import patch

from oel import d27lean, d222, d222lean, d222search, d222tasks, weighted_kernel


class Archive(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = json.loads((d222.HERE / "report.json").read_text())

    def test_pinned_evidence(self):
        with patch.object(d222tasks, "catalog", side_effect=AssertionError("source lookup")):
            tasks = d222tasks.check()["tasks"]
        self.assertEqual([t["code"] for t in tasks], [r["code"] for r in self.report["results"]])
        package = (d222tasks.ROOT / "orbit-evolution-lab/wolfram/D222Baseline.wl").read_text()
        for key in ("tasks", "report", "review"):
            digest = sha256((d222.HERE / f"{key}.json").read_bytes()).hexdigest()
            self.assertIn(f'{key}SHA="{digest}"', package)
        for name, render in (("D222Baseline", d222lean.render), ("D222Misses", d222lean.render_misses)):
            self.assertEqual(render(self.report), (d222.HERE / f"{name}.lean").read_text())

    def test_separate_review(self):
        self.assertEqual(len(d222lean.review_certs(self.report)), 8)
        broken = deepcopy(self.report)
        case = next(r for r in broken["results"] if r["code"] == 315)
        case["exclusions"].pop()
        with self.assertRaisesRegex(ValueError, "partition"):
            d222lean.review_certs(broken)

    def test_search_and_control_scores_are_separate(self):
        results = self.report["results"]
        enumerated = {r["code"] for r in results if r["rank"]}
        controls = {r["code"] for r in results if r["direct"] or r["window"]}
        self.assertLess(enumerated, controls)
        self.assertEqual(controls - enumerated, {11502, 23649, 28940})
        self.assertEqual({r["code"] for r in results if r["code"] not in controls
                          and len(r["exclusions"]) < 2}, {9450, 14235, 14252})
        for row in results:
            self.assertEqual(d222search.find(d222tasks.rows(row["code"])),
                             {k: v for k, v in row.items()
                              if k not in ("code", "direct", "window", "windowArgs")})

    def test_wrong_task_mislabelled_totals_and_invalid_terms(self):
        with self.assertRaisesRegex(ValueError, "task list"):
            d222lean.replay({"results": self.report["results"][1:]})
        bad = deepcopy(self.report)
        bad["results"][0]["exclusions"][0]["widthGain"] += 1
        with self.assertRaisesRegex(ValueError, "invalid exclusion"):
            d222lean.render_misses(bad)
        with self.assertRaisesRegex(ValueError, "unknown extra"):
            d222search.compile_price(d222tasks.rows(321), ["not-a-count"], 1)


class Kernel(unittest.TestCase):
    def test_false_obstruction_and_empty_credits(self):
        # Directly challenge the kernel, bypassing Python's rejections.
        with weighted_kernel._workspace() as (_, build, _):
            for name in d27lean._MODULES:
                build(name, weighted_kernel._core(name))
            build("OELPrice", d27lean._SUPPORT.read_bytes())
            build("D222Exclusion", d27lean._SUPPORT.with_name("D222Exclusion.lean").read_bytes())
            for name, prop in (
                ("NoGain", "D222.Witness 40338 2 [(1,1)]"),
                ("NoRoots", "OELPrice.Valid 321 1 ⟨[0,0],[1,1],[0]⟩ []"),
            ):
                with self.subTest(name=name), self.assertRaisesRegex(RuntimeError, "decide.*(failed|proved)"):
                    build(name, f"import D222Exclusion\nexample : {prop} := by decide +kernel\n".encode())
