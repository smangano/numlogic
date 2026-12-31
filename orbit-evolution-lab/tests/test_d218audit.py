"""The local replacement probe is a diagnostic on an already checked proof."""

import unittest

from oel import d218audit, weighted_kernel


class Audit(unittest.TestCase):
    def test_transitive_dependencies_and_fresh_arithmetic_probe(self):
        # The root uses via, which uses flip and grow. The trace's syntactic
        # mentions are deliberately wrong. No claim of mathematical necessity.
        declarations = b"""import Std
namespace Proposal
def u_inc (x : Nat) := x + 1
theorem u_grow (x : Nat) : x <= x + 1 := by omega
theorem u_unused (x : Nat) : x <= x + 1 := by omega
theorem u_flip (x y : Nat) : x * y = y * x := Nat.mul_comm _ _
theorem u_via (x y : Nat) : And (x <= u_inc x) (x * y = y * x) :=
  And.intro (u_grow x) (u_flip x y)
def pending : Prop := True
theorem accepted : pending -> forall x y : Nat, And (x <= u_inc x) (x * y = y * x) :=
  fun _ => u_via
end Proposal
"""
        trace = [dict(kind="def", name="inc"),
                 *(dict(kind="lemma", name=n, uses=[]) for n in ("grow", "unused", "flip", "via")),
                 dict(kind="premise", name="pending"),
                 dict(kind="goal", name="accepted", uses=["unused"])]
        with weighted_kernel._workspace() as (_, compile_module, replay):
            compile_module("D217Proof", declarations)
            compile_module("D217Checked", b"import D217Proof\n")
            replay(["D217Proof", "D217Checked"])
            self.assertEqual(d218audit.audit(compile_module, trace), dict(
                dependencies=["inc", "grow", "flip", "via"],
                replacements={"grow": "proved", "flip": "miss", "via": "miss"}))

            def tiny_budget(name, source):
                hook = "(Core.getMaxHeartbeats (← getOptions)).toUSize".encode()
                self.assertIn(hook, source)
                return compile_module(name, source.replace(hook, b"1"))

            self.assertEqual(d218audit.audit(tiny_budget, trace)["replacements"]["grow"],
                             "resource")

    def test_incomplete_extra_and_inconsistent_output_are_tool_errors(self):
        trace = [dict(kind="lemma", name="L"), dict(kind="goal", name="accepted")]
        row = "D218 u_L proved\n"
        for report in ("", row + row, "D218 u_L definition", "D218 u_other miss",
                       "D218 u_L maybe", row + "unexpected output"):
            with self.subTest(report=report), self.assertRaises(RuntimeError):
                d218audit.audit(lambda *_: report, trace)
        self.assertEqual(d218audit.audit(lambda *_: "D218 u_L resource", trace), dict(
            dependencies=["L"], replacements={"L": "resource"}))
        self.assertEqual(d218audit.audit(lambda *_: "D218 u_L unused", trace), dict(
            dependencies=[], replacements={}))

    def test_compiler_errors_are_not_a_failed_replacement(self):
        def fail(*_):
            raise RuntimeError("compiler fault")
        with self.assertRaisesRegex(RuntimeError, "compiler fault"):
            d218audit.audit(fail, [dict(kind="goal", name="accepted")])
