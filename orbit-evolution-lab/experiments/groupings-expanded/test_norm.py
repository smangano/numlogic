"""Compare normalize.inc to the Python definitions on synthetic tables only."""

import ctypes as c
from pathlib import Path
from random import Random
import subprocess
import sys
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from oel.grouping_edits import edit
from oel.grouping_reader import Moore, bounded_normalize


def packed(table):
    return (c.c_int * (3 * len(table.step)))(
        *(v for row, label in zip(table.step, table.label)
          for v in (*row, -1 if label is None else label)))


class NativeNormalization(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        library = str(Path(tmp.name) / "normalize.so")
        subprocess.run(["c++", "-std=c++17", "-O2", "-shared", "-fPIC", "-x", "c++",
                        str(HERE / "normalize.inc"), "-o", library], check=True)
        cls.lib = c.CDLL(library)
        i, p = c.c_int, c.POINTER(c.c_int)
        cls.lib.norm.argtypes = [i, p, i, p, i, p, p, p]
        cls.lib.joinraw.argtypes = [i, p, i, p, i, i, p]

    def check_norm(self, obs, raw, limit):
        table, moves, peak = (c.c_int * (3 * limit))(), (c.c_int * limit)(), c.c_int()
        size = self.lib.norm(len(obs.step), packed(obs), len(raw.step), packed(raw),
                             limit, table, moves, c.byref(peak))
        try:
            joint, expected_peak = bounded_normalize(obs, raw, limit=limit)
        except OverflowError:
            self.assertEqual(size, -1)
            return
        self.assertEqual(peak.value, expected_peak)
        self.assertEqual(size, joint.states)
        self.assertEqual(table[:3*size], packed(joint)[:])
        self.assertEqual(moves[:len(joint.moves)], list(joint.moves))
        return joint

    def check_join(self, a, b, limit):
        table = (c.c_int * (3 * limit))()
        size = self.lib.joinraw(a.states, packed(a), b.states, packed(b),
                                len(b.moves), limit, table)
        try:
            raw, _ = edit("join", None, SimpleNamespace(joint=a),
                          SimpleNamespace(joint=b), limit=limit)
        except OverflowError:
            self.assertEqual(size, -1)
            return
        self.assertEqual(size, len(raw.step))
        self.assertEqual(table[:3*size], packed(raw)[:])

    def test_random(self):
        rng = Random(108)
        def draw():
            n = rng.randrange(1, 19)
            return Moore(0, tuple((rng.randrange(n), rng.randrange(n)) for _ in range(n)),
                         tuple(rng.randrange(-2, 2) for _ in range(n)))

        for _ in range(250):
            obs, raw = draw(), draw()
            a = self.check_norm(obs, raw, 1024)
            b = self.check_norm(draw(), draw(), 1024)
            self.check_norm(obs, raw, rng.randrange(1, 150))
            self.check_join(a, b, rng.choice((8, 128, 1024)))

    def test_boundaries(self):
        single = Moore(0, ((0, 0),), (-1,))
        hidden = Moore(0, ((0, 0),) * 73, (-1,) * 73)
        self.check_norm(single, single, 1)
        pair = self.check_norm(single, single, 2)
        self.check_norm(single, hidden, 72)
        self.check_norm(single, hidden, 73)
        self.check_join(pair, pair, 1)
        self.check_join(pair, pair, 2)
        n = 100
        chain = Moore(0, tuple((min(i+1, n-1), i) for i in range(n)), (0,)*(n-1)+(1,))
        self.check_norm(single, chain, 2*n)


if __name__ == "__main__":
    unittest.main()
