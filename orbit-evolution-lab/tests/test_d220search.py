"""Reproduce the public D2.18 finite samples independently of the new certificates."""

from itertools import product
import unittest

from oel import d220search as search
from oel.d216controls import rows


def plan(kind="counter", pick=0, width=2, limit=3):
    return dict(kind=kind, pick=pick, width=width, limit=limit)


def tick(table, x):
    q = result = 0
    for j in range(x.bit_length() + 2):
        q, bit = table[2*q + ((x >> j) & 1)]
        result += bit << j
    return result // 2


def sampled_blocks():
    # Exhaust maps on every nonempty subset of the four residues. F(0) = 0
    # forces the image of 0 to be fixed when 0 is in the domain.
    table = rows(40338)
    samples = [(x, tick(table, x)) for x in range(4*64)]
    for length in (1, 2, 3):
        scale = 4 << length
        for mask in range(1, 16):
            domain = [r for r in range(4) if mask >> r & 1]
            choices = [[a for a in range(scale) if r or tick(table, a) == a] for r in domain]
            checks = [(x, y) for x, y in samples if x % 4 in domain]
            if any(y % 4 not in domain for _, y in checks):
                continue
            for values in product(*choices):
                image = dict(zip(domain, values))

                def insert(x):
                    return scale*(x//4) + image[x % 4]

                if all(tick(table, insert(x)) == insert(y) for x, y in checks):
                    yield dict(length=length, map=[[r, image[r]] for r in domain])


def sampled_counters():
    table = rows(40338)
    # The two known insertions V and W on residues 1 and 2. As in the
    # original sample, require strict gain on V without specifying its size.
    checks = [(x, tick(table, x), 8*x + 5*(x % 4) - 4, 8*x + 7 - x % 4)
              for x in range(1 << 11) if x % 4 in (1, 2)]
    for i, bits in enumerate(product(range(2), repeat=10), 1):
        def cost(x):
            k, total = x % 2, 0
            for digit in reversed(bin(x//4)[2:] if x >= 4 else ""):
                edge = 2*k + int(digit)
                k, total = bits[edge], total + bits[4+edge]
            return total + bits[8+k]

        if all(cost(y) <= cost(x) == cost(w) < cost(v) for x, y, v, w in checks):
            yield dict(index=i, step=list(bits[:4]), pay=list(bits[4:8]), stop=list(bits[8:]))


class Search(unittest.TestCase):
    def test_public_enumerations(self):
        blocks = list(sampled_blocks())
        self.assertEqual(blocks, [dict(length=3, map=[[1, 9], [2, 22]]),
                                  dict(length=3, map=[[1, 14], [2, 21]])])
        counters = list(sampled_counters())
        self.assertEqual([d["index"] for d in counters], [905, 908])
        for kind in ("block", "counter"):
            for i in (0, 1):
                task = plan(kind, pick=i)
                r = search.search(rows(40338), task)
                self.assertEqual(r, search.search(rows(40338), task))
                self.assertEqual(r["status"], "candidate")
                stats, = r["trace"]
                self.assertEqual(stats["blocks"], blocks)
                self.assertEqual(stats["fits"], 2)
                if kind == "block":
                    self.assertEqual(r["args"]["blocks"], [blocks[i]])
                else:
                    self.assertEqual(stats["tested"], 1024)
                    self.assertEqual(r["args"]["blocks"], blocks)
                    d = r["args"]["counter"]
                    self.assertEqual({k: d[k] for k in counters[i]}, counters[i])
                    self.assertTrue(d["credits"])
            self.assertEqual(search.search(rows(40338), plan(kind, pick=2))["status"], "miss")

    def test_empty_tail_and_padding(self):
        # On residue 1, V inserts 010 above the low pair. Counter 514
        # returns to its start on 010. With no higher 1 only 10 exists.
        v = dict(length=3, map=[[1, 9], [2, 22]])
        d = search.digit_counter(514)
        for y in (1, 2, 31, 1 << 128):
            self.assertEqual(search.score(d, 1, 8*y+2), search.score(d, 1, y))
        self.assertEqual((search.score(d, 1, 2), search.score(d, 1, 0)), (0, 1))
        self.assertIsNone(search._effect(d, 2, v))
        # F(6) = 1. A zero invented above the empty output would erase
        # counter 2's terminal charge and conceal a real increase.
        d = search.digit_counter(2)
        self.assertEqual(tick(rows(40338), 6), 1)
        self.assertEqual((search.score(d, 0, 6 >> 2), search.score(d, 1, 1 >> 2)), (0, 1))
        self.assertEqual(d["pay"][2] + d["stop"][d["step"][2]], 0)
        self.assertIsNone(search._credits(rows(40338), 2, (1, 2), d))

    def test_other_maps_on_short_and_long_inputs(self):
        table = rows(25902)
        for width, count in enumerate((2, 9, 14), 1):
            stats, = search.search(table, plan("block", width=width))["trace"]
            self.assertEqual(len(stats["blocks"]), count)
            for block in stats["blocks"]:
                image = dict(block["map"])

                def insert(x):
                    return ((x >> width) << (width+block["length"])) + image[x % (1 << width)]

                for r, y in product(image, (0, 1, 6, 31, 2**120-1, 2**127+3)):
                    x = (y << width) + r
                    self.assertIn(insert(x) % (1 << width), image)
                    self.assertEqual(tick(table, insert(x)), insert(tick(table, x)))
            self.assertEqual(search.search(table, plan(width=width))["status"], "miss")

    def test_negative_controls(self):
        for kind in ("block", "counter"):
            for code, query in ((13814, plan(kind)), (14247, plan(kind)),
                                (40338, plan(kind, width=1)), (40338, plan(kind, limit=2))):
                result = search.search(rows(code), query)
                self.assertEqual((result["status"], result["args"]), ("miss", None))

    def test_reject_bad_requests(self):
        for bad in (None, {}, plan("price"), dict(plan(), extra=True),
                    plan(width=0), plan(width=True), plan(limit=4), plan(limit=1.0),
                    plan(pick=False), plan(pick=-1), plan(pick=4096)):
            with self.subTest(plan=bad), self.assertRaises(ValueError):
                search.search(rows(40338), bad)
        with self.assertRaises(ValueError):
            search.search([[0, 1]]*6, plan())
        for bad in (0, True, 1.0, 1025):
            with self.assertRaises(ValueError):
                search.digit_counter(bad)
