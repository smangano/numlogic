"""D2.17 protections for the D2.16 data-only proof route."""

import unittest
from unittest.mock import patch

from oel import d216, d216gate as gate, d216lean
from oel.d216controls import rows
from oel.d216gate import constant
from oel.weighted_kernel import _workspace


TERM = constant("True.intro")
TASK = dict(rows=rows(7998), goal="cycles")
PROPOSAL = dict(kind="term", term=TERM)


class DirectSafety(unittest.TestCase):
    def test_native_references_rejected_even_in_unused_let(self):
        names = ("Lean.reduceBool", "Lean.reduceNat", "Lean.ofReduceBool",
                 "Lean.ofReduceNat", "Lean.trustCompiler")
        with patch.object(d216lean, "verify", side_effect=AssertionError):
            for name in names:
                term = ["let", constant("Bool"), constant(name), TERM]
                with self.subTest(name=name):
                    result = d216._check(TASK, dict(PROPOSAL, term=term))
                    self.assertEqual(result["status"], "rejected")
                    self.assertIn("native reduction", result["reason"])

    def test_transitive_native_reference_and_local_diagnostics(self):
        # The proof mentions an ordinary helper. Its disallowed dependency
        # must be caught before the let binding could force any reduction.
        task = b"""import Std
set_option linter.deprecated false in
def usesNative := Lean.reduceBool Bool.true
def D216.Target : Prop := True
"""
        with _workspace() as (folder, compile_module, replay):
            compile_module("D216Task", task)

            def compile_once(name, source):
                if name == "D216Gate" and (folder / "D216Gate.olean").exists():
                    self.assertEqual(source, (folder / "D216Gate.lean").read_bytes())
                    return ""
                return compile_module(name, source)

            attempts = [
                (["let", constant("Bool"), constant("usesNative"), TERM],
                 "disallowed axiom Lean.trustCompiler"),
                (["let", constant("Nat"), constant("Bool.true"), TERM], "let value"),
                (["app", constant("Nat.succ"), constant("Bool.true")], "argument 1 of Nat.succ"),
            ]
            for term, message in attempts:
                with self.subTest(message=message), self.assertRaisesRegex(ValueError, message):
                    gate.verify(compile_once, replay, term)

    def test_real_kernel_budget_exhaustion_on_a_small_term(self):
        # Lower the heartbeat ceiling only for this disposable decoder. An
        # equality by reduction of 220 successors suffices to cross it.
        with _workspace() as (_, compile_module, replay):
            compile_module("D216Task", b"import Std\ndef D216.Target : Prop := True\n")

            def tiny_budget(name, source):
                if name == "D216Gate":
                    normal = "(Core.getMaxHeartbeats (← getOptions)).toUSize".encode()
                    self.assertIn(normal, source)
                    source = source.replace(normal, b"32")
                return compile_module(name, source)

            nat = constant("Nat")
            count = ["nat", 220]
            rec = ["app", constant("Nat.rec", 1), ["lam", nat, nat], ["nat", 0],
                   ["lam", nat, ["lam", nat, ["app", constant("Nat.succ"), ["var", 0]]]], count]
            term = ["let", ["app", constant("Eq", 1), nat, rec, count],
                    ["app", constant("Eq.refl", 1), nat, count], TERM]
            with self.assertRaisesRegex(gate.ResourceLimit, "kernel heartbeat limit"):
                gate.verify(tiny_budget, replay, term)

    def test_typed_kernel_limit_stops_only_the_current_attempt(self):
        # Mirror the trusted command's markers instead of exhausting the CI
        # runner's stack or memory. All three originate at addDeclCore.
        for budget in ("recursion", "heartbeat", "memory"):
            reason = f"kernel {budget} limit"

            def compiler(name, _):
                if name == "D216Proof":
                    raise RuntimeError(f"lean failed: D216Proof.lean:2:0: error: D216_RESOURCE: {reason}")

            def verify(_task, _kind, term):
                gate.verify(compiler, self.fail, term)

            with self.subTest(budget=budget), patch.object(d216lean, "verify", verify):
                self.assertEqual(d216._check(TASK, PROPOSAL),
                                 dict(status="resource", reason=reason, trace=[], args=None))
        # A later submission still runs with its ordinary outcome.
        self.assertEqual(d216._check(dict(rows=rows(315), goal="cycles"),
                                     dict(kind="price", reader="bit", gap=1))["status"], "miss")

    def test_tool_failures_are_never_recoded_as_an_attempt(self):
        marker = "D216_RESOURCE: kernel recursion limit"
        for diagnostic in ("deep recursion detected", "D216Gate.lean:2:0: error: " + marker,
                           "D216Proof.lean:2:0: error: " + marker + "\nerror: bad import"):
            def compiler(name, _):
                if name == "D216Proof":
                    raise RuntimeError(diagnostic)

            with self.subTest(diagnostic=diagnostic), self.assertRaises(RuntimeError) as exc:
                gate.verify(compiler, self.fail, TERM)
            self.assertNotIsInstance(exc.exception, gate.ResourceLimit)
        with patch.object(d216lean, "verify", side_effect=RuntimeError("compiler fault")):
            with self.assertRaisesRegex(RuntimeError, "compiler fault"):
                d216._check(TASK, PROPOSAL)
