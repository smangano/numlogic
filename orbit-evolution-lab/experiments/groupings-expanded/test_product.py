"""Differential checks of the forward accelerator on independent controls."""
import ctypes as ct
from pathlib import Path
import random
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))

from oel.coverage import Reader, _closure
from oel.grouping_edits import uniform
from oel.grouping_product import product, scanner
from oel.grouping_reader import Moore, normalize
from oel.grouping_validation import CONTROLS, FLAT


def interleave(reader):
    return [x for row, v in zip(reader.step, reader.label)
            for x in (*row, -1 if v is None else v)]


class ProductParity(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build = tempfile.TemporaryDirectory()
        cls.addClassCleanup(build.cleanup)
        library = Path(build.name) / 'product.so'
        subprocess.run(['c++', '-std=c++17', '-O3', '-fPIC', '-shared', '-x', 'c++',
                        str(HERE / 'product.inc'), '-o', str(library)], check=True)
        cls.fast = ct.CDLL(str(library)).product
        i, p = ct.c_int, ct.POINTER(ct.c_int)
        cls.fast.argtypes = (i, i, p, i, p, p, p, i, i, p)
        cls.fast.restype = i

    def compare(self, code, joint):
        n = joint.states
        table = (ct.c_int * (3*n))(*interleave(joint))
        graph = product(code, joint)
        size = len(graph.step)
        reader = Reader(0, joint.step, ((1, 1),)*n, (0,)*n,
                        tuple(0 if x is None else x for x in joint.label))
        count = len(_closure(scanner(code), reader))
        edges = (ct.c_int * (2*size))()
        raw = (ct.c_int * (3*size))()
        forward, cuts = ct.c_int(), ct.c_int()

        def call(limit, s, d):
            return self.fast(code, n, table, limit, edges, ct.byref(forward),
                             ct.byref(cuts), s, d, None if s == -2 else raw)

        self.assertEqual(call(size - 1, -2, 0), -1)
        edge = graph.edges[len(graph.edges)//2]
        for pair, expected in (((-2, 0), None), ((-1, 0), uniform(graph)),
                               (edge, graph.split(edge))):
            result = call(size, *pair)
            self.assertEqual(result, len(graph.edges))
            self.assertEqual(edges[:2*result], [x for e in graph.edges for x in e])
            self.assertEqual((forward.value, cuts.value), (size, count))
            if expected is not None:
                self.assertEqual(raw[:], interleave(expected))

    def test_controls(self):
        rng = random.Random(50)
        for code, observation in CONTROLS.items():
            for n in (1, 2, 5, 12, 26):
                with self.subTest(code=code, n=n):
                    step = tuple((rng.randrange(n), rng.randrange(n)) for _ in range(n))
                    grouping = Moore(0, step, tuple(rng.randrange(n) for _ in range(n)))
                    self.compare(code, normalize(observation, grouping))

    def test_padding_and_dropped_wire(self):
        # On zeroes the scanner moves 0 -> 1 -> 2 -> 2, emitting (b, 1, 0).
        # The empty word suppresses the first b. A nonempty word finishing in
        # state 0 must advance the output reader for both emitted bits.
        grouping = Moore(0, ((1, 2), (2, 1), (0, 0)), (0, 1, 2))
        for b in (0, 1):
            digits = (2+b, 0, 5, 4, 4, 3)
            code = sum(v * 6**i for i, v in enumerate(digits))
            self.compare(code, normalize(FLAT, grouping))

    def test_largest_joint_with_silent_output(self):
        # Invalid high-zero states and valid endpoints both remember the length.
        step = tuple(((i+1) % 512,)*2 for i in range(512))
        joint = normalize(FLAT, Moore(0, step, tuple(range(512))))
        self.assertEqual(joint.states, 1024)
        self.compare(0, joint)


if __name__ == '__main__':
    unittest.main()
