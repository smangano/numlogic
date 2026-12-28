"""Regression tests for the untrusted generator. Lean checks the actual proof."""

import unittest
from dataclasses import replace
from pathlib import Path

from oel.coverage import Counterexample, Reader, Unsupported, example_reader, produce
from oel.coverage_lean import control
from oel.scanner import tick


HALVE = 6 + 6**3 + 6**5


class CoverageTests(unittest.TestCase):
    def test_saved_lean_data(self):
        saved = Path(__file__).resolve().parents[2] / "lean" / "OELCoverage1494Data.lean"
        self.assertEqual(control().encode("utf-8"), saved.read_bytes())

    def test_high_bits_and_trimming(self):
        reader = example_reader()
        witness, cuts = produce(1494, reader, {11}, {(1, 2): -2})
        self.assertEqual((witness, len(cuts)), (116, 80))
        self.assertEqual(len({row[:4] for row in cuts}), len(cuts))
        self.assertEqual({row[4] for row in cuts}, {-1, -2, -3, -4})
        # Compare the reader with ordinary, high-first binary strings.
        for x in range(1 << 12):
            bits = format(x, "b")
            s, h = reader.read(x)
            self.assertEqual(h, x.bit_length())
            self.assertEqual(s == 11, bits.startswith("1110100"))
            self.assertEqual(reader.label[s] == 1, bits.startswith("1110100"))
            self.assertEqual(reader.label[s] == 2, bits.startswith("1011"))

    def test_missing_edge_and_too_strong_bound(self):
        rows = ((0, 0), (1, 1), (2, 1), (0, 0), (0, 1), (0, 0))
        for graph in ({}, {(1, 2): -3}, {(1, 0): 1}):
            with self.assertRaises(Counterexample) as err:
                produce(1494, example_reader(), {11}, graph)
            x = err.exception.x
            self.assertEqual((x, tick(rows, x)), (116, 22))

    def test_signed_charges_and_dropped_bit(self):
        # The two possible dropped bits reach the same product key.
        # The larger credit comes from 1. Its actual prefix must survive.
        reader = Reader(0, ((1, 1),)*2, ((2, -1),)*2, (3, -2), (0, 1))
        graph = {(0, 0): 0, (1, 0): 6, (1, 1): 1}
        witness, cuts = produce(HALVE, reader, {0, 1}, graph)
        self.assertEqual(witness, 0)
        self.assertEqual({row[4] for row in cuts}, {1})
        for edge, expected in zip(graph, (0, 1, 3)):
            with self.assertRaises(Counterexample) as err:
                produce(HALVE, reader, {0, 1}, graph | {edge: graph[edge]-1})
            self.assertEqual(err.exception.x, expected)

    def test_nonvacuity_and_unsupported(self):
        # State 1 requires a high zero, which is never canonical.
        reader = Reader(0, ((1, 0),)*2, ((1, 1),)*2, (0, 0), (0, 0))
        with self.assertRaisesRegex(ValueError, "empty guard"):
            produce(HALVE, reader, {1}, {})
        # All-zero machine, negative input charges. A positive credit
        # cycle defeats this producer even for a guard accepting only 0.
        reader = replace(reader, step=((1, 1),)*2, pay=((-1, -1),)*2)
        with self.assertRaises(Unsupported):
            produce(0, reader, {0}, {(0, 0): 0})

    def test_invalid_tables(self):
        with self.assertRaisesRegex(ValueError, "reader"):
            replace(example_reader(), root=12)
        with self.assertRaisesRegex(ValueError, "nonsilent"):
            produce(1, example_reader(), {11}, {})
