"""D1 controls for sampling and screening. No development data."""
from itertools import product
import json
import unittest
from unittest.mock import patch

import probes
from oel import scanner


ZERO = [[0, 0]] * 6
HALF = [[0, 0], [0, 1]] * 3
IDENTITY = [[0, 0], [1, 0], [0, 1], [1, 1], [0, 0], [1, 0]]
FLUSH = [[1, 1], [2, 1], [2, 1], [0, 0], [2, 0], [1, 1]]
# Each 1 emitted consumes a disjoint 1,0,1 subsequence. The first tick
# emits at most floor(width/3) ones, then each tick at most halves the
# popcount. Thus the fifth result vanishes for every width <= 32.
TRIPLES = [[0, 0], [1, 0], [2, 0], [1, 0], [2, 0], [0, 1]]
COMMON = ("-", "even", "odd", "wide")
GUARDS = {"S": COMMON, "P": COMMON + ("tail", "width"), "T": COMMON}


def eligible(guard, x, y):
    return {"-": True, "even": not x & 1, "odd": bool(x & 1), "wide": x >= 4,
            "tail": x >> 1 == y >> 1, "width": x.bit_length() == y.bit_length()}[guard]


class ProbeTests(unittest.TestCase):
    def test_panels(self):
        first, other = probes.Pool([ZERO], 27), probes.Pool([TRIPLES], 27)
        inputs = {"fit": set(), "challenge": set()}
        for scope, guards in GUARDS.items():
            for guard in guards:
                fit = first.rows(scope, guard, "fit")
                self.assertEqual(first.rows(scope, guard, "contrast"), fit[:64])
                for phase, target, maximum in (("challenge", 2560, 96), ("fit", 256, 32)):
                    rows = first.rows(scope, guard, phase)
                    self.assertEqual(rows, other.rows(scope, guard, phase))
                    self.assertEqual(len(rows), target)
                    self.assertEqual(len(set(rows)), target)
                    self.assertTrue(all(eligible(guard, x, y) for x, y in rows))
                    xs = {x for x, _ in rows}
                    self.assertEqual(max(xs).bit_length(), maximum)
                    self.assertGreater(len({x.bit_length() for x in xs}), maximum - 8)
                    if scope != "P":
                        self.assertTrue(all(x == y for x, y in rows))
                        self.assertEqual(len(xs), target)
                    else:
                        if phase == "fit":
                            self.assertTrue({(x, y) for x, y in product(range(8), repeat=2)
                                             if eligible(guard, x, y)} <= set(rows))
                        self.assertTrue(any(x == y for x, y in rows))
                        for order in (int.__lt__, int.__gt__):
                            self.assertGreater(sum(order(x, y) for x, y in rows), target // 4)
                        if guard == "width":
                            self.assertGreater(sum(x >> 1 != y >> 1 for x, y in rows),
                                               target * 3 // 4)
                    inputs[phase].update(v for row in rows for v in row)
        self.assertTrue(inputs["fit"].isdisjoint(inputs["challenge"]))
        self.assertTrue(set(range(32)) <= inputs["fit"])
        self.assertEqual(first.rows("S", "-", "fit"), first.rows("T", "-", "fit"))
        self.assertNotEqual(first.rows("S", "-", "fit"),
                            probes.Pool([ZERO], 28).rows("S", "-", "fit"))
        self.assertEqual(first.stats()["fit"]["distinct_probes"], 0)

    def test_independent_evaluation(self):
        # Exercise zero, both flush columns, dropping the first bit,
        # canonicalizing between ticks and every observation and horizon.
        starts = list(range(40)) + [2**94, 2**95+11, 2**96-1]
        for table in (ZERO, HALF, IDENTITY, FLUSH, TRIPLES):
            rows = scanner.table(table)
            for x in starts:
                self.assertEqual(probes._tick(rows, x), scanner.tick(rows, x))
                for k, v in enumerate(scanner.orbit(rows, x, 6)):
                    expected = {"v": v, "w": v.bit_length(), "+w": 1+v.bit_length(),
                                "l": v % 4, "p": bin(v).count("1"), "h": int(bin(v)[2:4], 2)}
                    for kind, value in expected.items():
                        self.assertEqual(probes._observe(kind, (v,)), (value,))
                        claim = ("S", 0, -1, "-", "=", f"{kind}A{k}x", "2")
                        self.assertEqual(probes.violates([table], claim, x, x), value != 2)

    def test_replay_checks_premises(self):
        for guard in GUARDS["P"]:
            claim = ("P", 0, -1, guard, "<", "vA1y", "vA0x")
            for x, y in product(range(10), repeat=2):
                self.assertEqual(probes.violates([IDENTITY], claim, x, y),
                                 eligible(guard, x, y) and y >= x)
        unary = ("S", 0, -1, "-", "=", "vA1x", "0")
        self.assertFalse(probes.violates([IDENTITY], unary, 1, 2))
        with self.assertRaises(ValueError):
            probes.violates([IDENTITY], unary, -1, -1)

    def test_near_misses_and_fourth_failure(self):
        pool = probes.Pool([IDENTITY], 3)
        for n in (1, 2, 3):
            claim = ["S", 0, -1, "-", "<", str(n-1), "vA1x"]
            result = pool.screen(claim, "fit")
            self.assertEqual(result["failures"], n)
            self.assertTrue(result["complete"])
            self.assertTrue(result["replayed"])
            self.assertEqual(result["eligible"], 256)
            self.assertEqual(result["unevaluated"], 0)
            self.assertLess(result["witness"][0], n)
        claim = ("S", 0, -1, "-", "<", "2", "wA1x")
        # Exactly four violations (x < 4). The fourth can finish the panel.
        for last in (3, 255):
            rows = [(x, x) for x in range(256)]
            rows[3], rows[last] = rows[last], rows[3]
            pool = probes.Pool([IDENTITY], 3)
            with patch.object(pool, "rows", return_value=rows):
                result = pool.screen(claim, "fit")
            self.assertEqual(result["failures"], 4)
            self.assertEqual(result["complete"], last == 255)
            self.assertEqual(result["tried"], last + 1)
            self.assertEqual(result["unevaluated"], 255 - last)

    def test_hidden_failure(self):
        pool = probes.Pool([TRIPLES], 171)
        claim = ("S", 0, -1, "-", "=", "vA5x", "0")
        fit = pool.screen(claim, "fit")
        self.assertEqual(fit, {"target": 256, "tried": 256, "eligible": 256,
                               "failures": 0, "complete": True, "witness": None,
                               "out_of_scope": 0, "repeated": 0, "unevaluated": 0,
                               "replayed": None})
        challenge = pool.screen(claim, "challenge")
        self.assertEqual(challenge["failures"], 4)
        self.assertTrue(challenge["replayed"])
        x, y = challenge["witness"]
        self.assertEqual(x, y)
        self.assertGreater(x.bit_length(), 32)
        self.assertGreater(scanner.orbit(TRIPLES, x, 5)[-1], 0)

    def test_columns_against_direct_replay(self):
        tables = [HALF, IDENTITY, FLUSH]
        pool = probes.Pool(tables, -7)
        claims = [
            ("T", 0, 1, "odd", "<=", "+wA1x", "wB6x"),
            ("T", 0, 2, "-", "<", "pB4x", "lA1x"),
            ("P", 0, -1, "tail", "=", "vA1x", "vA1y"),
            ("P", 2, -1, "width", "<=", "hA2y", "+wA0x"),
            ("P", 1, -1, "wide", "<", "pA0y", "lA5x"),
            ("S", 2, -1, "even", "=", "hA3x", "vA0x"),
        ]
        for phase, claim in product(("fit", "challenge", "contrast"), claims):
            rows = pool.rows(claim[0], claim[3], phase)
            failed = []
            for i, row in enumerate(rows, 1):
                if probes.violates(tables, claim, *row):
                    failed.append(list(row))
                    if len(failed) == 4:
                        break
            result = pool.screen(claim, phase)
            self.assertEqual(result["tried"], i)
            self.assertEqual(result["witness"], failed[0] if failed else None)
            self.assertEqual(result["failures"], len(failed))
            self.assertEqual(result["complete"], i == len(rows))
            self.assertEqual(result["eligible"] + result["unevaluated"], len(rows))

    def test_actual_coverage_and_isolation(self):
        claim = ("T", 0, 1, "-", "<", "vA1x", "vB6x")
        pool = probes.Pool([IDENTITY, HALF], 8)
        for _ in range(2):
            self.assertEqual(pool.screen(claim, "fit")["tried"], 4)
        stats = json.loads(json.dumps(pool.stats()))
        fit = stats["fit"]
        self.assertEqual(fit["screens"], 2)
        self.assertEqual(fit["distinct_tables"], 2)
        self.assertEqual(fit["eligible"], 8)
        self.assertEqual(fit["distinct_probes"], 4)
        self.assertEqual(fit["distinct_seeds"], 4)
        self.assertEqual(fit["horizons"], [1, 6])
        self.assertEqual(fit["observations_by_tick"], {"1": 8, "6": 8})
        self.assertEqual(fit["distinct_seeds_by_tick"], {"1": 4, "6": 4})
        self.assertEqual(fit["scanner_steps"], 7 * 256)
        self.assertEqual(stats["challenge"]["scanner_steps"], 0)
        self.assertEqual(stats["contrast"]["distinct_seeds"], 0)
        fresh = probes.Pool([HALF, IDENTITY], 8)
        self.assertEqual(fresh.stats()["fit"]["screens"], 0)
        self.assertEqual(fresh.screen(claim, "fit")["failures"], 1)

    def test_replay_mismatch_blocks_screen(self):
        pool = probes.Pool([ZERO], 8)
        with patch.object(probes, "_tick", return_value=1), self.assertRaises(AssertionError):
            pool.screen(("S", 0, -1, "-", "=", "0", "vA1x"), "fit")
        self.assertEqual(pool.stats()["fit"]["screens"], 0)


if __name__ == "__main__":
    unittest.main()
