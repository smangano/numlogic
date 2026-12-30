"""D2.1 interpreter, scope, bounded expansion and typed state."""
import json
import unittest

from oel.d2lang import ResourceLimit, evaluate, inline, validate


def program(body, *defs):
    return {"defs": list(defs), "body": body}


def fn(name, params, body):
    return {"name": name, "params": [[k, t] for k, t in params], "body": body}


U, B = ["var", "u"], ["var", "b"]
ZERO, ONE, FALSE = ["int", 0], ["int", 1], ["bool", False]
INPUT = ["input"]
SIGNATURE = [("u", "int"), ("b", "bool")]
STEP = fn("advance", SIGNATURE, ["add", U, ["digit", B]])
FOLD = ["fold", INPUT, ZERO, "advance"]


class ProgramTests(unittest.TestCase):
    def test_json_and_trace(self):
        p = json.loads(json.dumps(program(FOLD, STEP)))
        self.assertEqual(validate(p), "int")
        trace = []
        self.assertEqual(evaluate(p, [], trace=trace), 0)
        self.assertEqual(trace, [])
        self.assertEqual(evaluate(p, [True, False, True], trace=trace), 2)
        self.assertEqual(trace, [
            {"op": "fold", "name": "advance", "index": i,
             "arg": bit, "before": before, "after": after}
            for i, (bit, before, after) in enumerate([
                (True, 0, 1), (False, 1, 1), (True, 1, 2)])])
        self.assertEqual(evaluate(p, [True]), 1)

    def test_call_scope_and_inline_under_parameter_renaming(self):
        # Swap types and reuse names deliberately. A substitution must use
        # the argument's outer environment, never the callee's.
        inc = fn("inc", [("b", "int")], ["add", ["var", "b"], ONE])
        take = fn("take", [("u", "bool"), ("b", "int")],
                  ["if", U, ["call", "inc", B], B])
        step = fn("advance", SIGNATURE, ["call", "take", B, U])
        p = program(FOLD, inc, take, step)
        expansion = inline(p, "advance")
        self.assertEqual(expansion, ["if", B, ["add", U, ONE], U])
        q = program(FOLD, fn("advance", SIGNATURE, expansion))
        for x in range(64):
            bits = [bool(x >> i & 1) for i in range(x.bit_length())]
            self.assertEqual(evaluate(p, bits), evaluate(q, bits))
        expansion[2][2][1] = -42
        self.assertEqual(evaluate(p, [True, True]), 2)

    def test_pair_carries_previous_bit_and_changed_positions(self):
        # Emit the change mask starting with previous bit 0.
        state = ["pair", "bool", "word"]
        change = ["xor", ["fst", U], B]
        step = fn("diff", [("u", state), ("b", "bool")],
                  ["pair", B, ["cat", ["snd", U], ["single", change]]])
        p = program(["fold", INPUT, ["pair", FALSE, ["word", []]], "diff"], step)
        self.assertEqual(validate(p), state)
        trace = []
        self.assertEqual(evaluate(p, [True, True, False, False], trace=trace),
                         [False, [True, False, True, False]])
        trace[-1]["after"][1][0] = False
        self.assertEqual(evaluate(p, []), [False, []])

    def test_repeat_with_index_and_nested_fold(self):
        tri = fn("tri", [("u", "int"), ("i", "int")], ["add", U, ["var", "i"]])
        n = ["fold", INPUT, ZERO, "advance"]
        p = program(["repeat", n, ZERO, "tri"], STEP, tri)
        trace = []
        self.assertEqual(evaluate(p, [True] * 4, trace=trace), 6)
        self.assertEqual([e["arg"] for e in trace[4:]], [0, 1, 2, 3])
        self.assertEqual(evaluate(program(["repeat", ["int", -2], ONE, "tri"], tri), []), 1)

    def test_signed_arithmetic_and_lazy_branch(self):
        negative = ["sub", ONE, ["int", 5]]
        self.assertEqual(evaluate(program(["mod", negative, ["int", -3]]), []), 2)
        self.assertEqual(evaluate(program(["mod", negative, ZERO]), []), 0)
        guard = ["and", ["lt", negative, ZERO], ["or", FALSE, ["not", FALSE]]]
        big = ["mul", ["int", 100], ["int", 100]]
        p = program(["if", guard, ["max", ONE, ZERO], big])
        self.assertEqual(evaluate(p, [], limits={"bits": 4}), 1)
        with self.assertRaises(ResourceLimit):
            evaluate(program(big), [], limits={"bits": 8})

    def test_word_bounds_and_explicit_zeros(self):
        bits = [True, False, False]
        p = program(["slice", INPUT, ["int", -5], ["int", 2]])
        self.assertEqual(evaluate(p, bits), [True, False])
        for index in (-1, 1, 3):
            self.assertIs(evaluate(program(["at", INPUT, ["int", index]]), bits), False)
        q = program(["pair", ["le", ONE, ["length", INPUT]], ["eq", INPUT, ["word", bits]]])
        self.assertEqual(evaluate(q, bits), [True, True])
        self.assertEqual(evaluate(q, [True]), [True, False])

    def test_reject_ill_typed_and_recursive_programs_before_execution(self):
        for p in (
            {}, {**program(ZERO), "extra": None}, program(["int", True]),
            program(["word", [1]]), program(["bool", 1]), program(["eq", ONE, FALSE]),
            program(["pair", ZERO]), program(["fst", INPUT]), program(U),
            program(["if", FALSE, ["call", "missing"], ONE]),
            program(["if", FALSE, ONE, FALSE]), program(["call", "advance", ZERO], STEP),
            program(FOLD, fn("advance", SIGNATURE, B)),
            program(FOLD, fn("advance", SIGNATURE, ["call", "advance", U, B])),
            program(ZERO, fn("x", [], INPUT)), program(ZERO, STEP, STEP),
            program(ZERO, fn("x", [("u", "bool"), ("u", "bool")], U)),
            program(ZERO, fn("x", [], ["call", "y"]), fn("y", [], ZERO)),
            program(ZERO, fn("../x", [], ZERO)), program(["repeat", ONE, ZERO, "advance"], STEP),
            program(["unknown"]), program(["call", {}]), program([[]]),
        ):
            with self.subTest(p=p), self.assertRaises(ValueError):
                validate(p)
        with self.assertRaises(ValueError):
            evaluate(program(ZERO), [1])
        with self.assertRaises(ValueError):
            evaluate(program(ZERO), [], limits={"steps": True})

    def test_hard_limits_and_no_partial_trace(self):
        p = program(FOLD, STEP)
        for axis, cap in (("steps", 6), ("allocation", 4), ("bits", 1), ("trace", 1)):
            trace = []
            with self.subTest(axis=axis), self.assertRaisesRegex(ResourceLimit, axis):
                evaluate(p, [True, False], trace=trace, limits={axis: cap})
            self.assertEqual(trace, [])
        keep = fn("keep", [("u", "int"), ("i", "int")], U)
        with self.assertRaisesRegex(ResourceLimit, "steps"):
            evaluate(program(["repeat", ["int", 2**63], ONE, "keep"], keep), [])
        cycle = ["not"]
        cycle.append(cycle)
        with self.assertRaisesRegex(ResourceLimit, "depth"):
            validate(program(cycle))
        with self.assertRaisesRegex(ResourceLimit, "nodes"):
            validate(program(["word", [True] * 512]))

    def test_inline_budget_is_independent_of_syntax_size(self):
        defs = [fn("f0", [], ONE)]
        for i in range(1, 12):
            prev = ["call", f"f{i - 1}"]
            defs.append(fn(f"f{i}", [], ["add", prev, prev]))
        p = program(["call", "f11"], *defs)
        self.assertEqual(evaluate(p, []), 2048)
        with self.assertRaisesRegex(ResourceLimit, "nodes"):
            inline(p, "f11")
