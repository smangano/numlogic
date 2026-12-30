"""Counterexample filters may share input words, never conclusions or future data."""
from copy import deepcopy
import unittest
from unittest.mock import patch

import d2
from oel import d2counterexamples as experiment
from oel import d2counteraudit as audit
from oel import d2lang, d2lean, d2proof
from oel.__main__ import read


def plan():
    return read(d2.EXAMPLES / "counterexample-plan.json")


def saved():
    return read(d2.EXAMPLES / "counterexamples.json")


def claim(slopes, digit, k, op):
    small = dict(plan(), slopes=[slopes], left_digits=[digit], right_seeds=[k])
    return next(p for p in experiment.stream(small) if p["op"] == op)


class Filters(unittest.TestCase):
    def test_plan_scopes_and_identity(self):
        proposals = experiment.stream(plan())
        self.assertEqual(len(proposals), 36)
        self.assertEqual(len({(tuple(p["left"]), tuple(p["right"]), p["op"])
                              for p in proposals}), 36)
        for changed in [dict(domain="canonical"), dict(order_seed=True), dict(right_seeds=[0]),
                        dict(fixed=[[], [0], [1]]), dict(slopes=[1, 1]), dict(left_digits=[True]),
                        dict(methods=experiment.METHODS[:-1]), dict(past_witnesses=[[]])]:
            with self.assertRaises(ValueError):
                experiment.stream(dict(plan(), **changed))

    def test_transfer_requires_re_evaluating_both_folds_on_exact_word(self):
        source = claim(1, 0, 2, "lt")
        word = d2proof.propose(source["claim"])["word"]
        self.assertEqual(word, [False, False])
        self.assertEqual(experiment.values(source["claim"], word), [2, 2])
        target = claim(1, 0, 1, "le")
        self.assertEqual(experiment.values(target["claim"], word), [2, 1])
        n, hit = experiment.screen(target, [((), 2), (tuple(word), 5)])
        self.assertEqual((n, hit["source"], hit["status"]), (2, 5, "screened"))
        self.assertEqual((hit["left"], hit["right"]), (2, 1))
        self.assertEqual(experiment.screen(target, [([False], 1)])[1], None)
        self.assertEqual(experiment.screen(claim(1, 1, 1, "le"), [(word, 2)])[1], None)
        self.assertEqual(experiment.screen(claim(2, 0, 1, "lt"), [(word, 2)])[1], None)

    def test_empty_word_and_resource_limit(self):
        p = claim(2, 1, 2, "eq")
        self.assertEqual(experiment.screen(p, [((), 1)])[1]["word"], [])
        with patch.object(d2lang, "evaluate", side_effect=d2lang.ResourceLimit("work")):
            self.assertEqual(experiment.screen(p, [((), 1)]), (1, None))

    def test_changed_updates_can_receive_a_nonempty_word_before_any_empty_word(self):
        # Unit fixture, outside the measured ordering. 00 gives (2, 2) on
        # the source and (3, 4) on a target which doubles both registers.
        source = dict(claim(1, 0, 2, "lt"), pair=1, seq=1)
        target = dict(claim(2, 0, 1, "eq"), pair=2, seq=2)
        arm = experiment._Arm("shared", plan())
        arm.step(source, audit._structural)
        arm.step(target, audit._structural)
        row = arm.rows[1]
        self.assertEqual((row["source"], row["word"], row["left"], row["right"]),
                         (1, [False, False], 3, 4))
        self.assertEqual(row["status"], "screened")

    def test_only_confirmed_words_enter_the_eligible_pool(self):
        source = dict(claim(1, 0, 2, "lt"), pair=1, seq=1)
        target = dict(claim(1, 0, 1, "le"), pair=2, seq=2)
        a = experiment._Arm("shared", plan())
        with self.assertRaises(RuntimeError):
            a.step(source, lambda *_: (_ for _ in ()).throw(RuntimeError("Lean unavailable")))
        self.assertFalse(any(a.pools.values()))
        self.assertEqual(a.rows, [])
        b = experiment._Arm("same", plan())
        for arm in (a, b):
            arm.step(source, audit._structural)
            arm.step(target, audit._structural)
        self.assertEqual(a.rows[1]["source"], 1)
        self.assertEqual(a.rows[1]["status"], "screened")
        self.assertEqual(b.rows[1]["status"], "refuted")
        self.assertIsNone(b.rows[1]["source"])
        self.assertEqual(a.pools[None], {(False, False): 1})

    def test_eager_disagreement_or_checker_failure_aborts(self):
        with patch.object(experiment, "screen", return_value=(1, {"status": "screened"})):
            with self.assertRaisesRegex(ValueError, "coverage"):
                experiment._execute(plan(), audit._structural)
        with patch.object(d2lean, "replay", side_effect=RuntimeError("bad toolchain")):
            with self.assertRaisesRegex(RuntimeError, "toolchain"):
                experiment.run(plan())


class Audit(unittest.TestCase):
    def test_all_reported_proofs_and_all_witnesses_including_skips(self):
        report = saved()
        result = audit.verify(plan(), report, replay=True)
        expected = {(r["seq"], None if r["word"] is None else tuple(r["word"]))
                    for arm in report["arms"] for r in arm["rows"] if r["status"] != "open"}
        self.assertEqual(result["replayed"], len(expected))
        self.assertEqual(result["replayed"], 42)
        self.assertEqual(audit.verify(plan(), report)["replayed"], 0)

    def test_frozen_comparisons_and_attribution(self):
        report = saved()
        arms = report["arms"]
        self.assertEqual([a["summary"]["calls_to_first"] for a in arms], [4, 4, 3, 2, 1])
        self.assertEqual([a["summary"]["lean_calls"] for a in arms], [30, 22, 11, 16, 6])
        self.assertTrue(all(a["summary"]["proofs"] == [4, 8, 12, 15, 18, 35] for a in arms))
        shared = arms[2]
        self.assertEqual(shared["summary"]["cross"], 18)
        analysis = report["analysis"]
        self.assertEqual(len(analysis["both_changed"]), 9)
        self.assertTrue(all(shared["rows"][i-1]["word"] == [] for i in analysis["both_changed"]))
        self.assertEqual([len(s["screens"]) for s in analysis["by_source"]], [11, 4, 4, 0, 0])
        for method, counts in [("same", (11, 8, 0)), ("fixed", (6, 13, 1)), ("shortest", (5, 14, 0))]:
            contrast = analysis["contrasts"][method]
            self.assertEqual(tuple(len(contrast[k]) for k in ("shared_only", "both", "control_only")),
                             counts)

    def test_reject_tampering_and_claim_reordering(self):
        original = saved()
        first_hit = next(i for i, row in enumerate(original["arms"][2]["rows"]) if row["source"])
        for change in [{"source": first_hit+1}, {"word": [None]}, {"lean_us": 5},
                       {"tests": True}, {"status": "refuted"}, {"elapsed_us": -1}]:
            report = deepcopy(original)
            report["arms"][2]["rows"][first_hit].update(change)
            with self.subTest(change=change), self.assertRaises(ValueError):
                audit.verify(plan(), report)
        for key in ("analysis", "claims", "plan_id"):
            with self.assertRaises(ValueError):
                audit.verify(plan(), dict(original, **{key: None}))
        with self.assertRaises(ValueError):
            audit.verify(dict(plan(), order_seed=1), original)

    def test_audit_does_not_trust_outputs(self):
        with patch.object(d2lean, "replay", return_value=("", [])):
            with self.assertRaisesRegex(ValueError, "Lean replay"):
                audit.verify(plan(), saved(), replay=True)
