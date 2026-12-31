"""A partial proof fixes only the low bits, with no constraint on the rest."""

import unittest

from oel import d217lock, scanner
from oel.d216controls import rows


SHORT = dict(kind="lock", width=2, period=2)
LONG = dict(kind="lock", width=5, period=6)


class Locks(unittest.TestCase):
    def test_validate_before_search(self):
        invalid = [None, [], dict(SHORT, kind="price"), dict(SHORT, prefix=0),
                   dict(SHORT, phase=1), dict(SHORT, code=13814), dict(kind="lock")]
        for key in ("width", "period"):
            invalid.extend(dict(SHORT, **{key: v}) for v in (0, -1, 7, False, 1.0, "2", None))
        for plan in invalid:
            with self.subTest(plan=plan), self.assertRaises(ValueError):
                d217lock.search(rows(40338), plan)
        with self.assertRaises(ValueError):
            d217lock.search([[0, 1]]*6, SHORT)

    def test_block_tick_agrees_with_both_boundary_inputs(self):
        for code in (13814, 40338, 7998):
            table = scanner.table(rows(code))
            for width in range(1, 7):
                m = 1 << width
                for word in range(m):
                    a, b = (scanner.tick(table, x) % m for x in (word, word+m))
                    self.assertEqual(d217lock._block_tick(table, width, word),
                                     a if a == b else None)

    def test_first_return_only_and_no_finite_prefix_guessing(self):
        # The word returns after two ticks, so four cannot be its first return.
        longer = d217lock.search(rows(40338), dict(SHORT, period=4))
        self.assertEqual(longer["status"], "miss")
        # On halving, 0 itself repeats, but the next high bit always matters.
        miss = d217lock.search(rows(7998), SHORT)
        self.assertEqual(miss, dict(status="miss", args=None, trace=[
            dict(width=2, period=2, tested=4, prefix=None, path=[])]))

    def test_certificate_cannot_change_the_statement(self):
        args = d217lock.search(rows(40338), SHORT)["args"]
        for bad in (None, dict(args, goal="cycles"), dict(args, period=1),
                    dict(args, prefix=True), dict(args, prefix=3), dict(args, width="2"),
                    dict(args, path=[1, 1, 1]), dict(args, path=[1, 2, 3]),
                    dict(args, path=[1, 4, 1]), dict(args, path=[1, True, 1])):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                d217lock.compile_support(self.fail, self.fail, bad)

    def test_lean_checks_the_residue_return(self):
        for code, plan, path in [(13814, LONG, [9, 20, 27, 29, 10, 23, 9]),
                                 (40338, SHORT, [1, 2, 1])]:
            task = dict(rows=rows(code), goal="cycles")
            result = d217lock.search(task["rows"], plan)
            self.assertEqual(result["status"], "candidate")
            args = result["args"]
            self.assertEqual(args, dict(width=plan["width"], period=plan["period"],
                                        prefix=path[0], path=path))
            self.assertEqual(result["trace"], [dict(args, tested=path[0]+1)])
            d217lock.verify(task, args)

    def test_lean_rejects_a_path_on_the_wrong_table(self):
        args = d217lock.search(rows(40338), SHORT)["args"]
        with self.assertRaises(ValueError):
            d217lock.verify(dict(rows=rows(7998), goal="cycles"), args)
