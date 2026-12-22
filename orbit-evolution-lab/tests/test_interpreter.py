"""Data-only interpreter checks on synthetic measurements and scanners."""

import unittest

from oel.interpreter import ResourceLimit, evaluate, measure
from oel.language import describe


HALVE = ((0, 0), (0, 1)) * 3
ONE = ((1, 0), (1, 0), (2, 1), (2, 1), (2, 0), (2, 0))


def n(i):
    return ["n", i]


def claim(expr):
    return ["main", ["return", expr, n(0), n(1)]]


class InterpreterTests(unittest.TestCase):
    def test_signed_arithmetic_predicates_and_lazy_if(self):
        negative = ["sub", n(1), n(8)]
        for expr, expected in ((negative, -7), (["mod", negative, ["sub", n(0), n(3)]], 2),
                               (["mod", n(4), n(0)], 0), (["max", negative, n(0)], 0),
                               (["num", ["bits", negative]], 7)):
            self.assertEqual(measure(claim(expr), HALVE)(0), expected)
        pred = ["and", ["lt", negative, n(0)],
                ["or", ["eq", n(1), n(2)], ["not", ["lt", n(1), n(1)]]]]
        self.assertIs(measure(["main", ["forall", pred]], HALVE)(0), True)
        expr = claim(["if", ["eq", n(1), n(1)], n(0), n(16)])
        self.assertEqual(evaluate(expr, HALVE, 0, limits={"bits": 1})["value"], 0)

    def test_vector_indexing_and_allocation(self):
        vector = ["push", 13, ["push", 2, ["nil"]]]
        for index, expected in ((n(0), 13), (n(1), 2), (n(2), 0), (["sub", n(0), n(1)], 0)):
            self.assertEqual(measure(claim(["get", vector, index]), HALVE)(17), expected)
        # nil, two pushes, index and result cost 1 + 1 + 2 + 1 + 4.
        report = evaluate(claim(["get", vector, n(0)]), HALVE, 0)
        self.assertEqual(report["allocation"], 9)

    def test_words_preserve_width_and_low_first_order(self):
        low = ["map", ["b", 0]]
        cat = ["cat", low, ["input"]]
        for expr, width, number in (
            (low, 3, 0), (cat, 6, 48),
            (["cut", cat, n(5), n(2)], 0, 0),
            (["cut", cat, ["sub", n(0), n(2)], n(16)], 6, 48),
            (["cut", cat, n(2), n(5)], 3, 4),
            (["map", ["xor", ["both", ["bit"], ["b", 1]], ["b", 1]]], 3, 1),
        ):
            self.assertEqual(measure(claim(["length", expr]), HALVE)(6), width)
            self.assertEqual(measure(claim(["num", expr]), HALVE)(6), number)
        expr = claim(["num", ["map", ["flip", ["bit"]]]])
        self.assertEqual(evaluate(expr, HALVE, 5),
                         {"value": 2, "steps": 11, "allocation": 11, "trace": []})
        self.assertEqual(evaluate(expr, HALVE, 0),
                         {"value": 0, "steps": 2, "allocation": 2, "trace": []})

    def test_tick_charges_every_position_including_flush(self):
        at = claim(["num", ["at", n(2)]])
        # Three nodes plus scans of 10 and 5, using six and five clocks.
        self.assertEqual(evaluate(at, HALVE, 10),
                         {"value": 2, "steps": 14, "allocation": 11, "trace": []})
        self.assertEqual(measure(at, ONE)(0), 1)
        expands = ((0, 0), (1, 0), (2, 1), (1, 1), (0, 1), (0, 1))
        with self.assertRaisesRegex(ResourceLimit, "bits"):
            evaluate(at, expands, 1, limits={"bits": 2})

    def test_simultaneous_registers_new_and_empty_word(self):
        tree = claim(["fold", ["pair", n(1), n(2)], ["add", ["v"], ["digit", ["bit"]]],
                      ["add", ["u"], ["new"]], ["sub", ["v"], ["u"]]])
        self.assertEqual(evaluate(tree, HALVE, 6, trace=True),
                         {"value": 4, "steps": 31, "allocation": 63,
                          "trace": [[1, 2], [2, 3], [4, 6], [7, 11]]})
        self.assertEqual(evaluate(tree, HALVE, 0, trace=True),
                         {"value": 1, "steps": 7, "allocation": 11, "trace": [[1, 2]]})
        self.assertEqual(evaluate(tree, HALVE, 6)["trace"], [])
        f = measure(tree, HALVE)
        tree[1][1][2] = n(0)
        self.assertEqual([f(x) for x in (6, 0, 6)], [4, 1, 4])
        count = claim(["fold", ["pair", n(0), n(0)],
                       ["if", ["eqb", ["bit"], ["b", 1]], ["add", ["u"], n(1)], ["u"]],
                       ["v"], ["u"]])
        self.assertEqual(measure(count, HALVE)(1234), (1234).bit_count())

    def test_helper_calls_and_inclusive_limits(self):
        tree = ["let", ["mul", ["param"], n(2)],
                ["return", ["apply", ["apply", ["num", ["input"]]]], n(0), n(1)]]
        exact = {"steps": 10, "allocation": 27, "bits": 4, "calls": 1, "cost": describe(tree)[0]}
        self.assertEqual(evaluate(tree, HALVE, 3, limits=exact)["value"], 12)
        for key, limit in exact.items():
            with self.subTest(key=key), self.assertRaisesRegex(ResourceLimit, key):
                evaluate(tree, HALVE, 3, limits={key: limit - 1})

    def test_frozen_runtime_bounds_and_deep_syntax(self):
        f = measure(claim(["num", ["input"]]), HALVE)
        self.assertEqual(f(1 << 4095), 1 << 4095)
        with self.assertRaisesRegex(ResourceLimit, "bits"):
            f(1 << 4096)
        digit = ["bit"]
        for _ in range(64):
            digit = ["flip", digit]
        with self.assertRaisesRegex(ResourceLimit, "steps"):
            measure(claim(["num", ["map", digit]]), HALVE)(1 << 4095)
        growing = claim(["fold", ["pair", n(1), n(0)], ["mul", ["u"], n(2)], ["v"], ["u"]])
        with self.assertRaisesRegex(ResourceLimit, "allocation"):
            measure(growing, HALVE)(1 << 1499)
        pred = ["eq", n(0), n(0)]
        for _ in range(379):
            pred = ["not", pred]
        self.assertIs(measure(["main", ["forall", pred]], HALVE)(0), False)
        with self.assertRaisesRegex(ResourceLimit, "cost"):
            measure(["main", ["forall", ["not", pred]]], HALVE)

    def test_reject_bad_inputs_and_out_of_scope_calls(self):
        for x in (-1, True, 0.5):
            with self.assertRaises(ValueError):
                evaluate(claim(n(0)), HALVE, x)
        for limit in ({"bits": 4097}, {"steps": -1}, {"allocation": True}, {"depth": 1}):
            with self.assertRaises(ValueError):
                evaluate(claim(n(0)), HALVE, 0, limits=limit)
        for tree in (claim(["apply", n(3)]), claim(["param"]), claim(["new"]),
                     ["let", ["apply", ["param"]], ["forall", ["eq", n(1), n(2)]]],
                     claim(["fold", ["pair", n(0), n(0)], ["new"], ["u"], ["v"]]),
                     claim(["if", ["eq", n(0), n(0)], n(1), ["repeat"]]),
                     claim(["num", ["map", ["n", 1]]])):
            with self.assertRaises(ValueError):
                measure(tree, HALVE)


if __name__ == "__main__":
    unittest.main()
