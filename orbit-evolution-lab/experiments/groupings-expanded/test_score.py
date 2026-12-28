"""Standalone native score differential tests on synthetic total graphs."""
import ctypes as ct
from itertools import product
from pathlib import Path
from random import Random
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from oel.grouping_graph import score, verify
from oel.grouping_search import signature


class ScoreTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        work = tempfile.TemporaryDirectory()
        cls.addClassCleanup(work.cleanup)
        lib = Path(work.name) / "score.so"
        subprocess.run(["c++", "-std=c++17", "-O3", "-fPIC", "-shared",
                        "-x", "c++", str(HERE / "score.inc"), "-o", str(lib)],
                       check=True)
        cls.native = ct.CDLL(str(lib)).score
        ints = ct.POINTER(ct.c_int)
        cls.native.argtypes = (ct.c_int, ints, ct.c_int, ints, ints, ct.POINTER(ct.c_ulonglong))
        cls.native.restype = ct.c_int

    def evaluate(self, moves, edges):
        n = len(moves)
        result = (ct.c_int * (n + 4))()
        mask = ct.c_ulonglong()
        flat = (ct.c_int * (2 * len(edges)))(*(v for edge in edges for v in edge))
        length = self.native(n, (ct.c_int * n)(*moves), len(edges), flat, result, ct.byref(mask))
        return length, tuple(result[:4+length]), mask.value

    def compare(self, moves, edges):
        proof = score(moves, edges)
        verify(moves, edges, proof)
        count, missing = signature(moves, edges)
        a, b = proof.rate.numerator, proof.rate.denominator
        expected = (a, b, b * proof.allowance, count, *proof.cycle)
        self.assertEqual(self.evaluate(moves, edges), (len(proof.cycle), expected, missing),
                         (moves, edges))

    def test_all_two_vertex(self):
        for moves in product((-2, -1, 0, 1, 2), repeat=2):
            for rows in product(((0,), (1,), (0, 1)), repeat=2):
                self.compare(moves, [(i, j) for i, row in enumerate(rows) for j in row])

    def test_language_boundaries(self):
        self.compare([1, -2], list(product(range(2), repeat=2)))
        self.compare([-2], [(0, 0)])
        self.compare([0], [(0, 0)])
        self.compare([-(2**31)], [(0, 0)])
        self.compare([1, -2, 0], [(0, 1), (0, 1), (1, 0), (2, 2)])

    def test_ties_and_transients(self):
        # Same root and same length, then a shorter cycle at a later root.
        tied = [(0, 1), (0, 2), (1, 0), (2, 0), (3, 1)]
        self.compare([1] * 4, tied)
        self.compare([1] * 4, tied + [(3, 3)])
        for n in (5, 17, 67):
            # Long transient and a single cycle whose period reaches n.
            self.compare([1] * (n - 1) + [-2], [(i, min(i + 1, n - 1)) for i in range(n)])
            self.compare([1] * (n - 1) + [-2], [(i, (i + 1) % n) for i in range(n)])

    def test_random(self):
        rng = Random(1729)
        for n in (1, 3, 5, 8, 13, 21, 34):
            for k in range(20):
                moves = rng.choices((-2, 1) if k % 2 else range(-5, 6), k=n)
                edges = sorted((i, j) for i in range(n)
                               for j in rng.sample(range(n), rng.randint(1, min(5, n))))
                self.compare(moves, edges)

    def test_size_limit_and_invalid_input(self):
        n = 1024
        self.assertEqual(self.evaluate([1] * n, [(i, i) for i in range(n)]),
                         (1, (1, 1, 0, 8, 0), (2**64 - 4) ^ sum(1 << (1 << d) for d in range(1, 6))))
        for edges in ([(0, 0), (0, 1)], [(0, 2), (1, 0)], [(1, 1), (0, 0)]):
            self.assertLess(self.evaluate([1, -2], edges)[0], 0)


if __name__ == "__main__":
    unittest.main()
