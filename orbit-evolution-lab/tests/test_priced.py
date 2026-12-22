"""Exact priced certificates, with direct integer checks on toy scanners."""

from copy import deepcopy
import json
import unittest
from unittest.mock import patch

from oel import priced
from oel.scanner import orbit

ZERO = ((0, 0), (0, 0)) * 3
HALVE = ((0, 0), (0, 1)) * 3
IDENTITY = ((0, 0), (1, 0), (0, 1), (1, 1), (0, 0), (0, 0))
# Emit the complement of the low input bit and discard everything else.
TOGGLE = ((1, 0), (2, 0), (2, 1), (2, 1), (2, 0), (2, 0))
# A lone one produces another one on the second zero after it.
LATE = ((0, 0), (1, 0), (2, 0), (1, 0), (0, 1), (1, 0))

WIDTH = dict(next=[0, 0], pay=[1, 1], end=[0], gap=1)
READER = dict(next=[1, 0, 0, 1], pay=[3, 1, 9, 4], end=[5, 0], gap=2)


def price(args, x):
    state = cost = 0
    while x:
        index = 2 * state + (x & 1)
        cost += args["pay"][index]
        state = args["next"][index]
        x //= 2
    return cost + args["end"][state]


def path_change(rows, args, x):
    """Follow one finite input through the graph without any pruning."""
    root = (1, *([-1] * args["gap"]), 0, 0)
    active = {(*root, 0): 0, (*root, 1): args["end"][0]}
    while x:
        active = {v: active[u] + delta for u in active
                  for v, delta in priced._edges(rows, args, u) if v[0] == x % 2}
        x //= 2
    return [total + extra for u, total in active.items()
            if (extra := priced._finish(rows, args, u)) is not None]


class PriceTests(unittest.TestCase):
    def test_comparisons_match_canonical_integer_prices(self):
        for rows in (ZERO, HALVE, IDENTITY, TOGGLE, LATE):
            for g in (1, 2):
                args = dict(READER, gap=g)
                for x in range(128):
                    y = orbit(rows, x, g)[-1]
                    self.assertEqual(path_change(rows, args, x),
                                     [price(args, y) - price(args, x)])

    def test_positive_packets_replay_without_producer(self):
        # On ZERO there is a positive cycle when pricing infinite image
        # padding. No such full-image cost belongs to a canonical output.
        padding = dict(next=[0, 1, 1, 1], pay=[100, 1, 1, 1], end=[0, 0], gap=1)
        for rows, args in ((ZERO, padding), (HALVE, WIDTH), (IDENTITY, READER),
                           (TOGGLE, dict(WIDTH, gap=2))):
            body = json.loads(json.dumps(priced.produce(rows, args)))
            with patch.object(priced, "produce", side_effect=AssertionError):
                priced.check(rows, args, body)

    def test_reject_price_increases(self):
        # On TOGGLE the zero input witnesses failure only for gap 1.
        # On LATE the decisive output appears on the final padding clock.
        self.assertEqual(orbit(TOGGLE, 0, 2), [0, 1, 0])
        self.assertEqual(orbit(LATE, 1, 2), [1, 2, 4])
        expensive_zero = dict(next=[0, 1, 0, 1], pay=[1]*4, end=[9, 0], gap=1)
        gain = dict(next=[1, 0, 1, 1], pay=[1, 10, 1, 1], end=[0, 0], gap=1)
        for rows, args in ((TOGGLE, WIDTH), (LATE, WIDTH), (LATE, dict(WIDTH, gap=2)),
                           (ZERO, expensive_zero), (HALVE, gain)):
            with self.assertRaises(ValueError):
                priced.produce(rows, args)

    def test_reject_malformed_components(self):
        for args in (dict(WIDTH, next=[True, 0]), dict(WIDTH, next=[0, 1]),
                     dict(WIDTH, gap=1.0), dict(WIDTH, gap=3), dict(WIDTH, gap=0),
                     dict(WIDTH, extra=0), dict(WIDTH, end=[-1]), dict(WIDTH, end=[False]),
                     dict(WIDTH, pay=[0, 1]), dict(WIDTH, pay=[1, 10**9+1]),
                     dict(WIDTH, next=[0]*12, pay=[1]*12, end=[0]*6)):
            with self.assertRaises(ValueError):
                priced.validate(args)
        with self.assertRaises(ValueError):
            priced.produce(((0, 1), (0, 1)) * 3, WIDTH)

    def test_reject_substitution_and_tampering(self):
        body = priced.produce(HALVE, WIDTH)
        for rows, args in ((ZERO, WIDTH), (HALVE, dict(WIDTH, gap=2)),
                           (HALVE, dict(WIDTH, end=[1]))):
            with self.assertRaises(ValueError):
                priced.check(rows, args, body)
        for bad in (dict(body, extra=None), dict(body, nodes=body["nodes"][1:]),
                    dict(body, nodes=body["nodes"] * 2), dict(body, binding=[])):
            with self.assertRaises(ValueError):
                priced.check(HALVE, WIDTH, bad)
        bad = deepcopy(body)
        bad["binding"][0] = False  # compares equal to integer zero
        with self.assertRaises(ValueError):
            priced.check(HALVE, WIDTH, bad)
        for i in range(len(body["nodes"])):
            for j in range(len(body["nodes"][i])):
                bad = deepcopy(body)
                bad["nodes"][i][j] += 1
                with self.assertRaises(ValueError):
                    priced.check(HALVE, WIDTH, bad)
            bad = deepcopy(body)
            bad["nodes"][i][-1] = float(bad["nodes"][i][-1])
            with self.assertRaises(ValueError):
                priced.check(HALVE, WIDTH, bad)


if __name__ == "__main__":
    unittest.main()
