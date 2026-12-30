"""Small hand-constructed obstructions independent of either D2.6 split."""
from copy import deepcopy
import unittest
from unittest.mock import patch

from oel import d24search, d25bmin, d26base


# R-L >= 0 and L >= 5 are preserved by both maps. The point (3,3)
# violates the goal on bit 0 but every admissible old atom accepts it at H=0.
TOY = dict(name="Five", start=[0, 5, 5], rows=[
    [0, [0, 0, 6], [1, 0, 1]], [0, [1, 0, 1], [0, 1, 1]]]*2)


class Obstruction(unittest.TestCase):
    def test_all_helpers_and_independent_replay(self):
        cert = d26base.obstruction(TOY)
        self.assertEqual(len(cert), 16)
        self.assertEqual(cert, [dict(aux=list(aux), point=[0, 3, 3, 0], word=[0])
                                for aux in d24search.AUX])
        with patch.object(d25bmin, "_masks", side_effect=AssertionError), \
                patch.object(d25bmin, "_prefixes", side_effect=AssertionError):
            self.assertIsNone(d26base.verify(TOY, cert))
            # A different valid obstruction can use two bits.
            for row in cert:
                row.update(point=[0, 3, 3, 0], word=[1, 0])
            self.assertIsNone(d26base.verify(TOY, cert))

    def test_inconclusive_and_mismatched(self):
        cert = d26base.obstruction(TOY)
        # Tripling both coordinates on bit 1 introduces extra congruences.
        changed = dict(TOY, rows=[TOY["rows"][0], [0, [3, 0, 0], [0, 3, 0]]]*2)
        self.assertIsNone(d26base.obstruction(changed))
        with self.assertRaisesRegex(ValueError, "separates"):
            d26base.verify(changed, cert)
        self.assertIsNone(d26base.obstruction(dict(TOY, start=[0, 4, 5])))
        self.assertIsNone(d26base.obstruction(dict(TOY, rows=[TOY["rows"][1]]*4)))

    def test_refuse_malformed_or_separable(self):
        cert = d26base.obstruction(TOY)
        for bad in (None, cert[:-1], cert[::-1], [cert[0]]*16):
            with self.assertRaises(ValueError):
                d26base.verify(TOY, bad)
        for change in (dict(aux=[False, -1, -1]), dict(point=[0, 3, 3, True]),
                       dict(point=[0, 2, 2, 0]), dict(point=[0, 3, 3, 1]),
                       dict(point=[1, 3, 3, 0]), dict(point=[0, 4, 3, 0]),
                       dict(word=[1]), dict(word=[]), dict(word=[False]),
                       dict(word=[1, 1, 0]), dict(extra=0)):
            broken = deepcopy(cert)
            broken[0].update(change)
            with self.subTest(change=change), self.assertRaises(ValueError):
                d26base.verify(TOY, broken)
