"""Typed helper identity, structural reachability and capture-free import."""
from copy import deepcopy
import unittest

from oel.d2helpers import analyze, reuse
from oel.d2lang import ResourceLimit, evaluate


def fn(name, params, body):
    return {"name": name, "params": params, "body": body}


def program(body, *defs):
    return {"body": body, "defs": list(defs)}


ZERO, ONE = ["int", 0], ["int", 1]
X, Y = ["var", "x"], ["var", "y"]
INC = fn("inc", [["x", "int"]], ["add", X, ONE])
STEP = fn("step", [["x", "int"], ["y", "bool"]], ["if", Y, ["call", "inc", X], X])
ADD = fn("plus", [["x", "int"], ["y", "int"]], ["add", X, Y])
TRI = fn("tri", [["x", "word"]], ["repeat", ["fold", X, ZERO, "step"], ZERO, "plus"])
SOURCE = program(["call", "tri", ["input"]], INC, STEP, ADD, TRI)


class HelperTests(unittest.TestCase):
    def test_transitive_dependencies_and_unused_aliases(self):
        duplicate = {**INC, "name": "extra"}
        entries = analyze(program(SOURCE["body"], *SOURCE["defs"], duplicate))
        inc, step, plus, tri, extra = [r["id"] for r in entries]
        self.assertRegex(inc, "^[a-f0-9]{64}$")
        self.assertEqual(inc, extra)
        self.assertEqual([r["used"] for r in entries], [True] * 4 + [False])
        self.assertEqual([r["dependencies"] for r in entries],
                         [[], [inc], [], [step, plus], []])
        self.assertEqual(entries[3]["definition"], TRI)
        self.assertEqual(entries[3]["result"], "int")
        entries[3]["definition"]["params"].clear()
        self.assertEqual(TRI["params"], [["x", "word"]])
        self.assertEqual(analyze(program(ZERO)), [])

    def test_structural_use_includes_conditionals_and_deduplicates_ids(self):
        extra = {**INC, "name": "other"}
        wrapper = fn("wrapped", [], ["if", ["bool", False], ["call", "inc", ZERO],
                                     ["call", "other", ONE]])
        rows = analyze(program(["call", "wrapped"], INC, extra, wrapper))
        self.assertTrue(all(row["used"] for row in rows))
        self.assertEqual(rows[-1]["dependencies"], [rows[0]["id"]])

    def test_bound_names_irrelevant_but_types_positions_and_dependencies_matter(self):
        def ids(p):
            return [r["id"] for r in analyze(p)]

        renamed = fn("foo", [["y", "int"]], ["add", Y, ONE])
        swapped = fn("bar", [["y", "int"], ["x", "bool"]],
                     ["if", X, ["call", "foo", Y], Y])
        self.assertEqual(ids(program(ONE, renamed, swapped)), ids(SOURCE)[:2])
        changed = {**INC, "body": ["add", X, ZERO]}
        for a, b in zip(ids(program(ZERO, changed, STEP)), ids(SOURCE)):
            self.assertNotEqual(a, b)
        rev = {**ADD, "name": "rev", "body": ["add", Y, X]}
        first = fn("first", [["x", "int"]], ZERO)
        second = fn("second", [["x", "bool"]], ZERO)
        self.assertEqual(len(set(ids(program(ZERO, ADD, rev, first, second)))), 4)

    def test_import_into_definition_preserves_scope_and_iteration_references(self):
        source = program(ZERO, *SOURCE["defs"], fn("unrelated", [], ONE))
        # Force freshening of call, fold, and repeat references. The alias
        # itself shadows the original fold step's name.
        caller = fn("caller", [["step", "word"]], ["call", "step", ["var", "step"]])
        target = program(["pair", ["call", "caller", ["input"]], ["call", "inc"]],
                         fn("inc", [], ["word", [True, False]]), fn("plus", [], ZERO), caller)
        before = deepcopy((source, target))
        p = reuse(source, "tri", target, "step")
        self.assertEqual(len(p["defs"]), 7)
        self.assertEqual(evaluate(p, [True, False, True, True]), [3, [True, False]])
        self.assertEqual(analyze(p)[3]["id"], analyze(source)[3]["id"])
        p["defs"][0]["params"].clear()
        p["defs"][4]["body"][1].clear()
        p["body"].clear()
        self.assertEqual((source, target), before)

    def test_max_name_and_pair_sort(self):
        key = "a" * 32
        p = program(ZERO, fn(key, [], ["word", [True, False]]),
                    fn("wrapped", [], ["pair", ONE, ["call", key]]))
        q = reuse(p, "wrapped", program(["call", "data"], fn(key, [], ZERO)), "data")
        self.assertEqual(analyze(q)[1]["result"], ["pair", "int", "word"])
        self.assertEqual(evaluate(q, []), [1, [True, False]])

    def test_invalid_target_unexpected_capture_and_resource_limits(self):
        for target in (program(["call", "alias", ONE]), program(["call", "inc", ZERO]),
                       program(ZERO, fn("alias", [], ZERO)), {"body": ZERO},
                       {**program(ZERO), "unused": 1}, program(ZERO, {})):
            with self.subTest(target=target), self.assertRaises(ValueError):
                reuse(SOURCE, "tri", target, "alias")
        for name, alias in (("tri", "bad/name"), ("missing", "alias")):
            with self.assertRaises(ValueError):
                reuse(SOURCE, name, program(ZERO), alias)
        with self.assertRaises(ValueError):
            analyze(program(ZERO, STEP))
        with self.assertRaises(ResourceLimit):
            reuse(SOURCE, "tri", program(["word", [True] * 511]), "alias")
