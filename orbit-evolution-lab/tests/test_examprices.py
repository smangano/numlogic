"""The three additional controls must replay the archived reader exactly."""
from itertools import chain
import unittest

from oel import d27lean, d222tasks, examcontrols, examiner, scanner


class LargePrices(unittest.TestCase):
    def test_price_panel(self):
        prices = {item["code"]: item for item in examcontrols.cases("price")}
        self.assertEqual(len(prices), 23)
        self.assertEqual(set(t["code"] for t in d222tasks.check()["tasks"]) - prices.keys(),
                         {5022, 13814, 13820, 14247, 28935, 40338, 40554})
        for code, r in examcontrols._large_prices().items():
            with self.subTest(code=code):
                _, data = examiner.evidence(prices[code])
                self.assertEqual(data[:4], [[r["gap"], 1], r["next"], r["pay"], r["end"]])
                self.assertTrue(all(len(row) == 32 for row in data[4:-1]))
                self.assertTrue(1 <= len(data[-1]) <= 32)
                slots = list(chain.from_iterable(data[4:]))
                table = scanner.table(d222tasks.rows(code))
                credits = d27lean._credits(table, r)
                self.assertEqual(len(slots), len(credits))
                for packed, (wires, a, t, zero, pos) in zip(slots, credits, strict=True):
                    self.assertEqual((packed >> 22) % 256, a)
                    self.assertEqual((packed >> 30) % 256, t)
                    self.assertEqual((packed >> 38) % 128, zero[0]+64 if zero else 0)
                    self.assertEqual((packed >> 45) % 128, pos[0]+64 if pos else 0)
                    self.assertEqual(packed >> 52, sum(q * 3**i for i, q in enumerate(wires)))
                    for b in (0, 1):
                        after, out = [], b
                        for q in wires:
                            q2, out = table[2*q+out]
                            after.append(q2)
                        idx = (packed >> (11*b)) % 2048
                        self.assertEqual(credits[idx][:3],
                                         (after, r["next"][2*a+b], r["next"][2*t+out]))

    def test_out_of_range_credit(self):
        table = scanner.table(d222tasks.rows(13815))
        for cap in ([-64], [64], [0, 1]):
            with self.subTest(cap=cap), self.assertRaises(ValueError):
                examcontrols._pages(table, {"gap": 1, "next": [0, 0]},
                                    [([0], 0, 0, cap, [])])
