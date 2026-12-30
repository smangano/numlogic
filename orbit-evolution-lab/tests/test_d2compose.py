"""D2.3 composition binds both claims and replays both induction proofs."""
from copy import deepcopy
import unittest
from unittest.mock import patch

from oel import d2compose, d2proof, weighted_kernel


def law(a, b, start=0, end=0):
    defs = [{"name": name, "params": [["u", "int"], ["b", "bool"]],
             "body": ["add", ["mul", ["int", 2], ["var", "u"]], digit]}
            for name, digit in (("zero", ["int", 0]), ("append", ["digit", ["var", "b"]]),
                                ("fill", ["int", 1]))]
    return {"law": {"defs": defs, "body": ["le", ["fold", ["input"], ["int", start], a],
                                                ["fold", ["input"], ["int", end], b]]}}


class Composition(unittest.TestCase):
    def setUp(self):
        self.left = d2proof.propose(law("zero", "append", start=-1))
        self.right = d2proof.propose(law("append", "fill", end=3))

    def test_lean_uses_both_dependencies(self):
        expected = law("zero", "fill", -1, 3)
        preview = d2compose.conclusion(self.left, self.right)
        self.assertEqual(preview, expected)
        preview["law"]["defs"].clear()
        with patch.object(d2proof, "propose", side_effect=AssertionError):
            claim, source = d2compose.compose(self.left, self.right)
        self.assertEqual(claim, expected)
        self.assertIn("Int.le_trans (D2Trial0.result x) (D2Trial1.result x)", source)
        self.assertEqual(source.count("apply fold_induction"), 2)
        self.assertIn("x.foldl D2Trial0.left (-1) ≤ x.foldl D2Trial1.right (3)", source)

    def test_reject_mismatched_middle_definitions_domain_and_evidence(self):
        for key, value in [(1, ["word", []]), (2, ["int", 1]), (3, "zero")]:
            bad = deepcopy(self.right)
            bad["claim"]["law"]["body"][1][key] = value
            with self.assertRaises(ValueError):
                d2compose.conclusion(self.left, bad)
        reordered = deepcopy(self.right)
        reordered["claim"]["law"]["defs"].reverse()
        altered = deepcopy(self.right)
        altered["claim"]["law"]["defs"][1]["body"] = ["int", 0]
        strict = deepcopy(self.right)
        strict["claim"]["law"]["body"][0] = "lt"
        for bad in (None, reordered, altered, strict, dict(self.right, source="trust me"),
                    dict(self.right, verdict="proved"), d2proof.propose(law("append", "zero"))):
            with self.assertRaises(ValueError):
                d2compose.compose(self.left, bad)

    def test_forged_induction_on_either_side_rejected_even_for_true_conclusion(self):
        # 0 ≤ append ≤ 0 is false on [true], although 0 ≤ 0 is true.
        for a, b, c in (("zero", "append", "zero"), ("fill", "append", "fill")):
            left = dict(self.left, claim=law(a, b))
            right = dict(self.right, claim=law(b, c))
            self.assertEqual(d2compose.conclusion(left, right), law(a, c))
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                d2compose.compose(left, right)

    def test_infrastructure_failure_is_not_a_refutation(self):
        with patch.object(weighted_kernel, "_workspace", side_effect=RuntimeError("missing Lean")):
            with self.assertRaisesRegex(RuntimeError, "missing Lean"):
                d2compose.compose(self.left, self.right)

    def test_replay_rejects_bad_initial_order(self):
        forged = dict(self.right, claim=law("append", "fill", end=-1))
        with self.assertRaisesRegex(ValueError, "Lean rejected"):
            d2compose.compose(self.left, forged)

    def test_audit_includes_the_derived_theorem(self):
        def compile_module(name, source, **kwargs):
            if name != "D2Audit":
                return ""
            self.assertEqual(source.decode().splitlines()[1:], [
                "#print axioms D2Trial0.result", "#print axioms D2Trial1.result",
                "#print axioms D2Composition.result"])
            return ("'D2Trial0.result' does not depend on any axioms\n"
                    "'D2Trial1.result' does not depend on any axioms\n"
                    "'D2Composition.result' depends on axioms: [sorryAx]\n")
        with patch.object(weighted_kernel, "_workspace") as workspace:
            workspace.return_value.__enter__.return_value = None, compile_module, lambda modules: None
            with self.assertRaisesRegex(RuntimeError, "axioms"):
                d2compose.compose(self.left, self.right)
