"""D2.5b generator, split isolation, evidence and training regression tests."""
from collections import Counter
from copy import deepcopy
from random import Random
import unittest
from unittest.mock import patch

import d2
from oel import d2journal, d24check, d24lean, d25b, d25bgen as gen, d25labels, d25model
from oel.__main__ import read


def fixtures():
    return (read(d2.EXAMPLES / "generated-plan.json"), read(d2.EXAMPLES / "generated.json"))


class Generator(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.plan, cls.corpus = fixtures()

    def test_quota_grammar_and_split(self):
        cases = self.corpus["cases"]
        self.assertEqual(self.plan, self.corpus["plan"])
        self.assertEqual(Counter((c["size"], c["split"]) for c in cases),
                         {(size, split): n for size in range(1,4)
                          for split, n in (("train",600),("test",120))})
        self.assertEqual(len({d2journal.encode(c["task"]["rows"]) for c in cases}), len(cases))
        assignments, seeds = {}, set()
        for c in cases:
            gen.check_reference(c["reference"], c["size"])
            self.assertEqual(gen.family(c["task"]), c["family"])
            self.assertEqual(assignments.setdefault(c["family"], c["split"]), c["split"])
            self.assertGreater(c["lower"]["closest"], 0)
            self.assertEqual(c["lower"]["lower"], c["size"])
            for j in range(1, 1+(3 if c["split"] == "train" else 2)):
                seed = d25b._seed(self.plan, c["task"], j)
                self.assertNotIn(seed, seeds)
                seeds.add(seed)
        self.assertEqual(Counter(assignments.values()), {"train":1713, "test":351})
        self.assertEqual(len(seeds), 6120)

    def test_no_leakage_by_relabelling(self):
        # Change constants, exchange states, flip digit order and apply (-R,-L).
        task = self.corpus["cases"][1440]["task"]
        changed = []
        for s, f, g in reversed(task["rows"]):
            changed.append([1-s, [g[1],g[0],3], [f[1],f[0],-3]])
        self.assertEqual(gen.family(task), gen.family(dict(task, rows=changed, start=[1,0,0])))
        # Both machines double the gap and add a constant, ignoring the
        # different first-register dynamics and every affine offset.
        t = dict(task, rows=[[1,[1,0,1],[-1,2,0]]]*4)
        u = dict(task, rows=[[1,[0,1,2],[-2,3,2]]]*4)
        self.assertEqual(gen.family(t), gen.family(u))

    def test_zero_threshold_is_a_real_condition(self):
        # This input exposed a dropped P>=0 when generating the first batch.
        rng = Random(int(d2journal.digest(["D25b", self.plan["seed"], 1, False]), 16))
        gen.draw(rng, 1, False)
        task, ref = gen.draw(rng, 1, False)
        gen.check_reference(ref, 1)
        self.assertEqual(ref["clauses"][0][-1], 0)
        self.assertNotEqual(ref["clauses"][0][1:3], [-1,1])
        with self.assertRaises(ValueError):
            gen.check_reference(dict(ref, clauses=[]), 1)
        for c in ([-1, 3, -1, 0, 0, 0], [-1, 1, 0, 0, 0, 4], [-1, 1, 1, 0, 4, 0],
                  [-1, 0, 1, 1, 0, 0]):
            with self.assertRaises(ValueError):
                gen.check_reference(dict(ref, clauses=[c]), 1)

    def test_fail_closed(self):
        for key, value in (("budget",True), ("quotas",[]), ("test_replicas",4),
                           ("methods",["guided"]), ("attempt_limit",0)):
            with self.assertRaises(ValueError):
                gen.validate(dict(self.plan, **{key:value}))
        with self.assertRaisesRegex(ValueError, "unfilled"):
            gen.generate(dict(self.plan, attempt_limit=1))
        little = dict(self.plan, quotas=[dict(self.plan["quotas"][0],train=1,test=1)])
        data = gen.generate(little)
        gen.verify(little, data)
        for field in ("task","reference","split","size","lower","failure","family"):
            bad = deepcopy(data)
            bad["cases"][0][field] = None
            with self.assertRaisesRegex(ValueError, "evidence changed"):
                gen.verify(little, bad)
        with patch.object(gen.d24lean, "replay", side_effect=ValueError("bad proof")):
            with self.assertRaisesRegex(RuntimeError, "failed batch"):
                gen.verify(little, data, replay=True)

    def test_streamed_model_equals_d25(self):
        previous = read(d2.EXAMPLES / "evolution.json")
        audit = read(d2.EXAMPLES / "evolution-deletions.json")
        examples = d25labels.examples(previous, audit, [])
        names = sorted({e["task"] for e in examples})
        counts = d25b.Counts()
        for name in names:
            counts.add([e for e in examples if e["task"] == name])
        original = d25model.fit(examples, [], names)
        for key in ("weights","examples","winners","retained"):
            self.assertEqual(counts.model()[key], original[key])

    def test_reference_proofs_in_each_stratum(self):
        chosen = {}
        for c in self.corpus["cases"]:
            chosen.setdefault((c["size"], any(c["reference"]["aux"])), c)
        self.assertEqual(len(chosen), 5)
        sample = chosen[3, False]
        self.assertEqual(sample["task"]["name"], "M1441")
        self.assertEqual(sample["lower"]["closest"], 4)
        jobs = gen.references({"cases": [sample]})
        self.assertEqual(d24lean.render(jobs)[0],
                         (d2.EXAMPLES / "GeneratedM1441.lean").read_text())
        with patch.object(d24check, "_z3", side_effect=AssertionError):
            self.assertEqual(gen.prove(gen.references({"cases": chosen.values()})),5)
