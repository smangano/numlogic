"""D2.11 saved first hits, independent bit scans and malformed witnesses."""
import csv
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from oel import d28, d211, d211lean, scanner


class Gaps(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.path = Path(__file__).resolve().parents[1] / "examples/d2/d211-gaps.csv"
        with cls.path.open(newline="") as f:
            cls.records = list(csv.reader(f))

    def test_saved_pairs(self):
        rows, summary = d211.verify(self.path)
        self.assertEqual(rows, [tuple(map(int, r)) for r in self.records[1:]])
        self.assertEqual(summary, dict(gaps=400, routePairs=400, clockPairs=400,
                                       uniquePaths=560, uniqueTicks=696443,
                                       maxTicks=3044, maxInputBits=403))
        self.assertEqual(json.loads(json.dumps(summary)), summary)
        # At gap 1 the route pair has equal times. At 400 the clock pair
        # has equal entrances. Neither task requires both distinctions.
        self.assertEqual(rows[0], (1, 1, 1, 1, 2, 1, 5, 2, 3, 1, 7))
        self.assertEqual(rows[-1][6:], (5, 2, 3, 2, 2558))
        sources = d211lean.render(rows)
        self.assertEqual(sum(s.count("theorem hit") for s in sources.values()), summary["uniquePaths"])
        for name, source in sources.items():
            self.assertEqual(source.encode(), self.path.with_name(name + ".lean").read_bytes())

    def test_byte_tick_against_bit_scanner(self):
        rows = scanner.table(d28.decode(14031))
        seeds = list(range(512)) + [(1 << i) + extra for i in (15, 16, 17, 399, 400, 401)
                                    for extra in (-1, 0, 1)]
        for x in seeds:
            self.assertEqual(d211._tick(x), scanner.tick(rows, x), x)

    def test_axiom_audit(self):
        names = ["lift", "route"]
        good = "'lift' does not depend on any axioms\n'route' depends on axioms: [propext, Quot.sound]\n"
        d211lean._check_axioms(good, names)
        for bad in (good.splitlines()[0], good.replace("route", "other"),
                    good.replace("Quot.sound", "sorryAx"), good + good):
            with self.assertRaises(RuntimeError):
                d211lean._check_axioms(bad, names)

    def reject(self, records, reason):
        with TemporaryDirectory() as temp:
            path = Path(temp) / "gaps.csv"
            with path.open("w", newline="") as f:
                csv.writer(f).writerows(records)
            with self.assertRaisesRegex(ValueError, reason):
                d211.verify(str(path))

    def test_shape_and_order(self):
        head, first, *rest = self.records
        self.reject([head[:-1], first, *rest], "header")
        self.reject([head, first + ["0"], *rest], "eleven decimal")
        self.reject([head, first[:-1], *rest], "eleven decimal")
        self.reject(self.records[:-1], "gaps 1 through 400")
        self.reject(self.records + [first], "gaps 1 through 400")
        self.reject([head, first, first, *rest[1:]], "in order")
        self.reject([head, rest[0], first, *rest[1:]], "in order")

    def test_fields_and_distinctions(self):
        for row, column, change, message in (
            (1, 1, "0", "odd ending"), (1, 6, "2", "odd ending"), (1, 6, "129", "odd ending"),
            (1, 2, "0", "entrance"), (1, 9, "3", "entrance"),
            (1, 5, "0", "first-hit time"), (1, 8, "4097", "first-hit time"),
            (1, 3, "-1", "decimal"), (1, 3, "1.0", "decimal"), (1, 3, "1_0", "decimal"),
            (1, 4, "1", "no route distinction"), (1, 10, "6", "no clock distinction"),
            (2, 3, "5", "conflicting first hits"), (3, 9, "1", "conflicting first hits"),
            (1, 9, "2", "input 10 first hits zero at tick 7 via 1"),
            (1, 10, "5", "input 10 did not hit zero by tick 5"),
            # The path from 10 also reaches zero via 1 at tick 13, with the
            # same phase. Only the earlier hit at tick 7 is admissible.
            (1, 10, "13", "input 10 first hits zero at tick 7 via 1"),
        ):
            with self.subTest(row=row, column=column, change=change):
                records = self.records.copy()
                records[row] = records[row].copy()
                records[row][column] = change
                self.reject(records, message)
