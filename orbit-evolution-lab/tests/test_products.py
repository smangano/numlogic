"""Cross-check the induction tables against direct integer calculations."""

import json
import unittest
from dataclasses import replace
from unittest.mock import patch

from oel import products


def scanner(code):
    return tuple(divmod(code // 6**i % 6, 2) for i in range(6))


HALVE = ((0, 0), (0, 1)) * 3
IDENTITY = [[0, 0], [0, 1]]
MASK = [[0, 1], [0, 0]]
STATEFUL = [[1, 0], [0, 1], [0, 1], [1, 1]]


def proposal(rank, k=0, p=1):
    return {"rank": rank, "delay": k, "period": p}


def word(x):
    return [int(d) for d in bin(x)[2:][::-1]] if x else []


def emit(table, bits):
    q = 0
    result = 0
    for i, b in enumerate(bits):
        q, out = table[2*q + b]
        result += out * 2**i
    return result


def tick(rows, x):
    return emit(rows, word(x) + [0, 0]) // 2


def failure(product, x):
    state = product.initial
    for bit in word(x):
        state = product.advance(state, bit, False)
    return product.fails(state)


class ProductTests(unittest.TestCase):
    def test_binary_replay(self):
        for rows, args in [(HALVE, proposal(IDENTITY)), (HALVE, proposal(STATEFUL)),
                           (scanner(17262), proposal(MASK, p=2))]:
            proof = json.loads(json.dumps(products.produce(rows, args)))
            with patch.object(products, "_generate", side_effect=AssertionError):
                products.check(rows, args, proof)

    def test_terminals_and_projection(self):
        for code, floor, period in [(321, 1, 2), (25902, 0, 1)]:
            rows = scanner(code)
            proof = products.terminal(rows, floor, 1, period)
            products.check_terminal(rows, floor, 1, period, proof)
            with self.assertRaises(ValueError):
                products.check_terminal(rows, floor, 1, period, proof, (0, 1))
        proof = products.terminal(HALVE, 0, 0, 1, mark=(0, 1))
        products.check_terminal(HALVE, 0, 0, 1, proof, mark=(0, 1))
        source, target = scanner(13173), scanner(17262)
        proof = products.projection(source, target)
        products.check_projection(source, target, proof)
        with self.assertRaises(ValueError):
            products.check_projection(source, HALVE, proof)
        with self.assertRaises(products.Counterexample) as exc:
            products.projection(target, source)
        x = exc.exception.x
        self.assertNotEqual(tick(target, x) // 2, tick(source, x // 2))

    def test_counterexamples(self):
        for code in (20918, 29127):
            with self.assertRaises(products.Counterexample) as exc:
                products.produce(scanner(code), proposal(IDENTITY))
            self.assertEqual(exc.exception.x, 0)
            with self.assertRaises(products.Counterexample) as exc:
                products.terminal(scanner(code), 0, 0, 1)
            self.assertEqual(exc.exception.x, 0)
        rows = scanner(17262)
        with self.assertRaises(products.Counterexample) as exc:
            products.produce(rows, proposal(MASK))
        self.assertTrue(failure(products._binary(rows, proposal(MASK)), 5))
        x = exc.exception.x
        y = tick(rows, x)
        self.assertNotEqual(x, y)
        self.assertGreaterEqual(emit(MASK, word(y)), emit(MASK, word(x)))
        for code, floor, period, witness in [(321, 1, 2, 86), (25902, 0, 1, 511)]:
            rows = scanner(code)
            with self.assertRaises(products.Counterexample):
                products.terminal(rows, floor, 0, period)
            bad = products._terminal(rows, floor, 0, period, (1, 0))
            self.assertTrue(failure(bad, witness))
        # A multi-digit witness detects reversing the path the wrong way.
        with self.assertRaises(products.Counterexample) as exc:
            products.produce(scanner(321), proposal(MASK, 1, 2))
        self.assertEqual(exc.exception.x, 12)

    def test_compare_with_integer_semantics(self):
        # Force long zero runs and high padding, including F(x) = 0, F(0) > 0,
        # length growth, two-state ranks and all possible marker predicates.
        inputs = [*range(256), (1 << 111) + 3, (1 << 130) - 1]
        for rows in (HALVE, scanner(0), scanner(321), scanner(17262),
                     scanner(25902), scanner(29127), scanner(13173)):
            target = scanner(17262)
            project = products._projection(rows, target)
            for rank, k, p, mark in [(MASK, 0, 2, (1, 0)), (IDENTITY, 1, 1, (0, 1)),
                                     (STATEFUL, 2, 3, (1, 1)), (MASK, 5, 3, (0, 0))]:
                binary = products._binary(rows, proposal(rank, k, p))
                terminal = products._terminal(rows, 1, k, p, mark)
                for x in inputs:
                    orbit = [x]
                    for _ in range(k + p):
                        orbit.append(tick(rows, orbit[-1]))
                    y = orbit[1]
                    changed = orbit[k] != orbit[-1]
                    smaller = emit(rank, word(y)) < emit(rank, word(x))
                    markers = "".join(str(mark[b]) for b in word(x))
                    self.assertEqual(failure(binary, x), changed and not smaller)
                    self.assertEqual(failure(terminal, x), changed and "11" not in markers)
                    self.assertEqual(failure(project, x), y // 2 != tick(target, x // 2))

    def test_damaged_proof(self):
        rows, args = scanner(17262), proposal(MASK, p=2)
        good = products.produce(rows, args)
        with self.assertRaises(ValueError):
            products.check(HALVE, args, good)
        for field, i, j, value in (("states", 0, 0, 0), ("states", 0, 1, True),
                                   ("states", 1, 3, 100), ("edges", 0, 0, -1),
                                   ("edges", 0, 1, 0), ("edges", 0, 0, False)):
            proof = json.loads(json.dumps(good))
            proof[field][i][j] = value
            with self.assertRaises(ValueError):
                products.check(rows, args, proof)
        for proof in ({}, dict(good, binding=[False] + good["binding"][1:]),
                      dict(good, states=[], edges=[]), dict(good, edges=good["edges"][:-1]),
                      dict(good, states=good["states"] * 2, edges=good["edges"] * 2)):
            with self.assertRaises(ValueError):
                products.check(rows, args, proof)
        # Forge a graph with correct root and closed edges but a false final test.
        bad_args = proposal(MASK)
        bad = products._binary(rows, bad_args)
        proof = products._generate(replace(bad, accepts=lambda state: True))
        with self.assertRaisesRegex(ValueError, "endpoint"):
            products.check(rows, bad_args, proof)

    def test_bad_domains(self):
        for args in (None, {}, proposal([]), proposal([[0, 1]]), proposal(IDENTITY * 17),
                     proposal([[0, 1], [1, 1]]), proposal([[0, True], [0, 1]]),
                     proposal(MASK, False), proposal(MASK, -1), proposal(MASK, p=0),
                     proposal(MASK, 7, 2), dict(proposal(MASK), other=1)):
            with self.assertRaises(ValueError):
                products.validate(args)
        for rows in (None, HALVE[:4], ((0, 1),) * 6, ((3, 0),) * 6,
                     HALVE[:4] + ((2, 1), (0, 0))):  # even the unreachable state
            with self.assertRaises(ValueError):
                products.produce(rows, proposal(IDENTITY))
        for floor, mark in [(-1, (1, 0)), (65, (1, 0)), (1, None),
                            (1, (0, 2)), (1, (True, False))]:
            with self.assertRaises(ValueError):
                products.terminal(HALVE, floor, 0, 1, mark)
        with patch.object(products, "MAX_STATES", 1):
            with self.assertRaisesRegex(ValueError, "limit"):
                products.produce(HALVE, proposal(IDENTITY))
