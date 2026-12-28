"""Compare the fast editor to independent Python on unrelated machines."""

from ctypes import CDLL
import json
from pathlib import Path
from random import Random
import subprocess
from tempfile import TemporaryDirectory
import unittest

import prepare
import replay
import search
from oel.grouping_graph import admits
from oel.grouping_product import product
from oel.grouping_validation import INCREMENT
from oel.grouping_edits import fresh
from oel.grouping_reader import normalize
from oel.grouping_search import observation


class SearchTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        work = TemporaryDirectory()
        cls.addClassCleanup(work.cleanup)
        library = Path(work.name)/"fast.so"
        subprocess.run(["c++", "-O3", "-std=c++17", "-shared", "-fPIC",
                        str(prepare.ENGINE/"fast.cc"), "-o", str(library)], check=True)
        cls.lib = CDLL(str(library))

    def test_edit_semantics(self):
        word = (1,)*6
        rng = Random(92)
        judge = search.Judge(self.lib, INCREMENT, word)
        starts = [search.unpack(prepare.build(INCREMENT, word)["starts"]["reference"])]
        starts += [normalize(observation(INCREMENT), fresh(rng)) for _ in range(6)]
        for joint in starts:
            table = search.flat(joint)
            choices = search.edits(table, False)
            n = joint.states
            self.assertEqual(len(set(choices)), 3*n*(n-1))
            samples = [(op,) for op in choices] if n < 9 else []
            samples.extend(tuple(rng.choice(choices) for _ in range(1+i%3)) for i in range(120))
            for ops in samples:
                expected = replay.apply(INCREMENT, joint, list(map(list, ops)))
                g = product(INCREMENT, expected)
                path = admits(expected.moves, g.edges, word)
                status, size, child = judge.evaluate(table, ops)
                self.assertEqual(size, expected.states)
                self.assertEqual(status, "path" if path else "valid")
                self.assertEqual(child, None if path else expected)

    def test_determinism(self):
        word = (1,)*6
        start = search.unpack(prepare.build(INCREMENT, word)["starts"]["reference"])
        for arm in ("merge", "redirect", "walk"):
            def run():
                doc = search.run(self.lib, INCREMENT, word, start, arm, 1, 2000)
                return json.loads(search.encode(doc))
            result = run()
            self.assertEqual(result["rounds"], run()["rounds"])
            self.assertEqual(replay.replay(INCREMENT, word, start, result).states, result["states"])
