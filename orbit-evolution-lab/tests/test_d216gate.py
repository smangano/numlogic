"""D2.16 data-only proof submissions against an independently fixed target."""

import unittest

from oel import d216gate as gate
from oel.d216gate import constant
from oel.weighted_kernel import _workspace


NAT = constant("Nat")
ZERO = ["nat", 0]
VAR = ["var", 0]
# The deliberately untrusted dependency is a rejection fixture only.
TASK = """import Std
def D216.Target : Prop := ∀ n : Nat, Nat.succ n = n + 1
axiom unavailable : D216.Target
theorem viaAxiom : D216.Target := unavailable
""".encode()


class DirectTerm(unittest.TestCase):
    def test_replay_new_local_measurement(self):
        # let f : Nat → Nat := fun x => Nat.succ x
        # fun n => @Eq.refl Nat (f n)
        term = ["let", ["forall", NAT, NAT], ["lam", NAT, ["app", constant("Nat.succ"), VAR]],
                ["lam", NAT, ["app", constant("Eq.refl", 1), NAT, ["app", ["var", 1], VAR]]]]
        clean = gate.validate(term)
        self.assertEqual(clean, term)
        self.assertIsNot(clean[1][1], NAT)
        with _workspace() as (_, compile_module, replay):
            compile_module("D216Task", TASK)
            replay(["D216Task"])
            gate.verify(compile_module, replay, term)

    def test_disallowed_or_unproved_terms(self):
        weak = ["app", constant("Eq.refl", 1), NAT, ZERO]
        attempts = [
            (constant("True.intro"), "wrong target"),
            (weak, "wrong target"),
            (constant("Bool.false"), "wrong target"),
            (constant("D216Gate.check"), "outside the challenge"),
            (constant("D216.accepted"), "unknown constant"),
            (constant("Eq.refl"), "wrong universe"),
            (constant("unavailable"), "disallowed axiom"),
            (constant("viaAxiom"), "disallowed axiom"),
        ]
        with _workspace() as (folder, compile_module, replay):
            compile_module("D216Task", TASK)
            # Identical trusted decoder for every test. The compiler is a
            # fresh process for each candidate even on this shared fixture.
            def compile_once(name, source):
                if name == "D216Gate" and (folder / "D216Gate.olean").exists():
                    self.assertEqual(source, (folder / "D216Gate.lean").read_bytes())
                    return ""
                return compile_module(name, source)

            for term, reason in attempts:
                with self.subTest(term=term), self.assertRaisesRegex(ValueError, reason):
                    gate.verify(compile_once, replay, term)

    def test_syntax_and_malformed_inputs_cannot_reach_compiler(self):
        malformed = [
            None, "by decide", {}, (), [], ["import", "D216Task"], ["sort", 17],
            ["app", NAT], ["nat", True], ["nat", -1], ["nat", 2**256],
            ["const", "Nat", [True]], ["const", "Nat", [0]*17],
            constant("sorryAx", 0), constant("N..x"), constant("Nat\n#eval 0"),
            constant('x"]\nrun_elab '), constant("x" * 193), constant("a$b"),
            ["var", 0], ["lam", VAR, VAR], ["lam", NAT, ["var", 1]],
            ["let", NAT, VAR, ZERO], ["forall", NAT, ["var", 1]],
            ["lam", NAT, VAR, NAT], ["app"] + [NAT]*34,
        ]
        deep = NAT
        for _ in range(130):
            deep = ["lam", NAT, deep]
        huge = NAT
        for _ in range(3):
            huge = ["app"] + [huge]*13
        wide = constant("n"*192)
        for _ in range(2):
            wide = ["app"] + [wide]*21
        # Under 2048 JSON tags, but over 2048 kernel expression nodes.
        packed = ["app"] + [["app"] + [["app"] + [ZERO]*12]*10]*10
        for term in [*malformed, deep, huge, wide, packed]:
            with self.assertRaises(ValueError):
                gate.verify(self.fail, self.fail, term)

    def test_tool_errors_invalidate_instead_of_rejecting(self):
        def broken(name, _):
            if name == "D216Proof":
                raise RuntimeError("Lean failed: deterministic timeout")
        with self.assertRaisesRegex(RuntimeError, "timeout"):
            gate.verify(broken, self.fail, constant("True.intro"))
