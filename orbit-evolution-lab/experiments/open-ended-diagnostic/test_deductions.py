"""Synthetic deduction/replay tests plus local finite tests of the public inequalities."""
from collections import Counter
from pathlib import Path
import tempfile
import unittest

import bounds
import comparisons
import complete
import deductions
import diagnostic as d
import proof
from oel import scanner


def S(g, op, l, r, a=0):
    return ("S", a, -1, g, op, l, r)


def P(g, op, l, r):
    return ("P", 0, -1, g, op, l, r)


def T(g, op, l, r):
    return ("T", 0, 1, g, op, l, r)


class Deductions(unittest.TestCase):
    def test_transfer_and_guards(self):
        pool, steps = deductions.close({S("-", "<=", "wA1x", "wA0x")}, 2)
        self.assertIn(P("width", "<=", "wA1x", "wA0y"), pool)
        self.assertIn(P("width", "<=", "wA1y", "wA0x"), pool)
        self.assertNotIn(P("tail", "<=", "wA1x", "wA0y"), pool)
        self.assertIn(S("odd", "<=", "wA2x", "wA1x"), pool)
        self.assertNotIn(S("-", "<=", "wA1x", "wA0x", 1), pool)
        self.assertTrue(all(i > j for i, (_, _, parents) in enumerate(steps) for j in parents))
        guarded, _ = deductions.close({S("odd", "<", "vA1x", "vA0x")}, 2)
        self.assertIn(S("odd", "<=", "vA1x", "vA0x"), guarded)
        self.assertNotIn(S("odd", "<", "vA2x", "vA1x"), guarded)
        self.assertNotIn(S("-", "<", "vA1x", "vA0x"), guarded)
        self.assertNotIn(P("odd", "<", "vA1y", "vA0y"), guarded)

    def test_order_and_context(self):
        roots = {T("-", "<=", "vA1x", "vB1x"),
                 S("even", "<", "vA2x", "vA1x")}
        plain, _ = deductions.close(roots, 2)
        broad, _ = deductions.close(roots, 2, True)
        self.assertNotIn(T("even", "<", "vA2x", "vB1x"), plain)
        self.assertIn(T("even", "<", "vA2x", "vB1x"), broad)
        self.assertIn(T("even", "<=", "wA2x", "wB1x"), broad)
        self.assertNotIn(T("even", "<", "wA2x", "wB1x"), broad)
        self.assertNotIn(T("odd", "<", "vA2x", "vB1x"), broad)
        self.assertNotIn(T("-", "<=", "vA2x", "vB2x"), broad)

    def test_equality(self):
        roots = {P("tail", "<=", "vA1x", "vA1y"), T("-", "=", "vA1x", "vB1x")}
        broad, _ = deductions.close(roots, 2, True)
        self.assertIn(P("tail", "=", "vA1x", "vA1y"), broad)
        self.assertIn(P("tail", "=", "wA2x", "wA2y"), broad)
        self.assertNotIn(P("-", "=", "vA1x", "vA1y"), broad)
        self.assertNotIn(T("-", "=", "vA2x", "vB2x"), broad)

    def test_premise_needs_verification_but_not_contrast(self):
        origin = S("-", "<=", "wA1x", "wA0x")
        target = P("width", "<=", "wA1x", "wA0y")
        roots = dict(codex={"S - <= wA1x wA0x any"}, claude=set())
        for ok in [True, False]:
            data = [(1, 9, origin, ok, False), (2, 13, target, True, True)]
            r = deductions.report(data, roots, 2, 2)
            self.assertEqual(r["counts"]["all"]["primary"]["bindings"], int(ok))

    def test_continuation_no_new_order(self):
        tables = [[[0, 0], [0, 1]] * 3, [[0, 0], [1, 0], [0, 1], [1, 1], [0, 0], [1, 0]]]
        rows = [[7, 9, S("-", "<=", "wA1x", "wA0x")],
                [3, 9, S("-", "<=", "vA0x", "vA1x")]]
        with tempfile.TemporaryDirectory() as td:
            path = Path(td) / "test.gz"
            writer = d.Journal(path)
            self.assertEqual(complete.finish(rows, tables, writer, float("inf")), "finished")
            writer.close()
            log = list(d.lines(path))
            counts, verified, _ = complete.replay(rows, tables, log, False)
            self.assertEqual(verified, {7})
            self.assertEqual(counts["refuted"], 1)
            with self.assertRaises(ValueError):
                complete.replay(rows[::-1], tables, log, False)
            log[0][2]["certificate"].pop()
            with self.assertRaises(ValueError):
                complete.replay(rows, tables, log, False)


class PublicComparisons(unittest.TestCase):
    def test_summary_and_certificates(self):
        text = (d.HERE/"comparisons.tsv").read_text()
        tables = complete.read(d.HERE/"tables.json")
        totals = comparisons.verify(text, tables)
        counts = Counter()
        for (scope, method), n in totals.items():
            counts[method] += n
        self.assertEqual(counts, dict(extended=425, width_bounds=303, top_pair=32,
                                      common_high_part=12, strict_low_bits=8))
        # Validate the mathematical list independently of attribution or private logs.
        for _, claim in comparisons.records(text):
            result = proof.produce(claim, tables)
            self.assertEqual(result["kind"], "proof", claim)
            self.assertTrue(proof.verify(claim, tables, result["certificate"]), claim)

    def test_padded_prefix(self):
        for t in complete.read(d.HERE/"tables.json"):
            for r in range(16):
                for k in (1, 2):
                    for high in (0,1,7,29):
                        self.assertEqual(bounds.low2(t,r,k),
                                         scanner.orbit(t, r + 16*high, k)[-1] % 4)

    def test_insufficient_conditions(self):
        half = [[0,0],[0,1]] * 3
        zero = [[0,0]] * 6
        self.assertFalse(bounds.common_high_part(half, zero))
        self.assertFalse(bounds.top_pair(zero))
        self.assertFalse(bounds.explain(T("odd","<","vA1x","vB1x"),
                                        [half,half],[bounds.properties(half)]*2))


if __name__ == "__main__":
    unittest.main()
