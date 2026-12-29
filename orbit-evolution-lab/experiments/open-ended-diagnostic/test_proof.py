"""D1 instrument tests. Only synthetic scanners are used."""
import json
from pathlib import Path
import sys
import unittest
from itertools import product
from operator import eq, le, lt
from unittest.mock import patch

import proof

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from oel.scanner import orbit, table
sys.path.pop(0)


# HALF emits each bit immediately, ID one column later. GROW emits a 1
# on the second zero after each 1, exercising the *last* flush column.
# NONZERO emits 1 on both startup zeros, hence takes zero to 1.
HALF = [[0, 0], [0, 1]] * 3
ID = [[0, 0], [1, 0], [0, 1], [1, 1], [0, 0], [1, 0]]
GROW = [[0, 0], [1, 0], [2, 0], [1, 0], [0, 1], [1, 0]]
NONZERO = [[1, 1], [2, 1], [2, 1], [0, 0], [2, 0], [1, 1]]
GUARDS = ("-", "even", "odd", "wide", "tail", "width")
OPS = {"<": lt, "<=": le, "=": eq}


def premise(guard, x, y):
    return {"-": True, "even": x % 2 == 0, "odd": x % 2 == 1, "wide": x >= 4,
            "tail": x // 2 == y // 2, "width": x.bit_length() == y.bit_length()}[guard]


def terms(claim, tables, x, y):
    def value(term):
        rows = table(tables[claim[1] if term[1] == "A" else claim[2]])
        raw = x if term[3] == "x" else y
        n = orbit(rows, raw, int(term[2]))[-1]
        return n if term[0] == "v" else n.bit_length()

    return value(claim[5]), value(claim[6])


def full_invariant(claim, tables):
    """Even false claims have a closed reachable set. Test termination checks."""
    start, alphabet, advance, _ = proof._machine(claim, tables)
    queue, seen = [start], {start}
    for state in queue:
        for x, y in alphabet:
            child = advance(state, x, y)
            if child not in seen:
                queue.append(child)
                seen.add(child)
    return list(map(list, queue))


class ProofTests(unittest.TestCase):
    def test_controls(self):
        report = json.loads(json.dumps(proof.controls()))
        self.assertEqual((report["applicable"], report["verified"], report["unsupported"]),
                         (3, 3, 3))
        supplied = report["manual"]
        claim, tables, cert = supplied["claim"], report["tables"], supplied["certificate"]
        with patch.object(proof, "_machine", side_effect=AssertionError), \
                patch.object(proof, "produce", side_effect=AssertionError):
            self.assertTrue(proof.verify(claim, tables, list(reversed(cert))))
            for i in range(len(cert)):
                self.assertFalse(proof.verify(claim, tables, cert[:i]+cert[i+1:]))
            self.assertFalse(proof.verify(claim, [ID], cert))
            self.assertFalse(proof.verify(claim, tables, cert+cert))
            cert[0][1] = True
            self.assertFalse(proof.verify(claim, tables, cert))

    def test_coverage_and_limits(self):
        claim = ("S", 0, -1, "-", "=", "wA2x", "wA0x")
        self.assertTrue(proof.applicable(claim))
        for term in ("0", "1", "2", "vA2x", "pA2x", "lA2x", "hA2x",
                     "+wA0x", "wA3x", "wB2x", "wA1y", "wA20x", ""):
            bad = (*claim[:5], term, claim[6])
            self.assertFalse(proof.applicable(bad))
            self.assertEqual(proof.produce(bad, []), {"kind": "unsupported"})
            self.assertFalse(proof.verify(bad, [], []))
        for limit in (0, 1):
            self.assertEqual(proof.produce(claim, [ID], limit), {"kind": "exhausted"})
        with self.assertRaises(ValueError):
            proof.produce(claim, [[[0, 1], [0, 0]] * 3])

    def test_prefixes_match_orbits(self):
        pairs = list(product(range(6), repeat=2)) + [
            (4, 7), (13, 12), (1, 255), (128, 1), (0, 257),
            (2**131 + 37, 2**131 + 111), (2**134, 0)]
        for rows, obs, g, i, j in product((GROW, NONZERO), "vw", GUARDS, range(3), range(3)):
            claim = ("P", 0, -1, g, "<", f"{obs}A{i}y", f"{obs}A{j}x")
            start, _, advance, fails = proof._machine(claim, [rows])
            for x, y in pairs:
                a, b = terms(claim, [rows], x, y)
                state = start
                for k in range(max(x.bit_length(), y.bit_length())):
                    state = advance(state, (x >> k) & 1, (y >> k) & 1)
                for _ in range(2):
                    context = claim, x, y, state
                    self.assertEqual(state[1], premise(g, x, y), context)
                    self.assertEqual(fails(state), premise(g, x, y) and a >= b, context)
                    end = state
                    for _ in range(2*max(i, j)):
                        end = advance(end, 0, 0)
                    self.assertEqual(end[2], (a > b) - (a < b), context)
                    # Try the same numbers with noncanonical high zeros.
                    for _ in range(3):
                        state = advance(state, 0, 0)

    def test_search_and_replay(self):
        tables = [HALF, ID, GROW, NONZERO]
        for guard, op, obs in product(GUARDS, OPS, "vw"):
            claims = [
                ("P", 0, -1, guard, op, obs+"A2x", obs+"A1y"),
                ("P", 1, -1, guard, op, obs+"A0y", obs+"A2x"),
                ("P", 2, -1, guard, op, obs+"A2y", obs+"A2x"),
                ("P", 3, -1, guard, op, obs+"A1x", obs+"A2y"),
            ]
            if guard in GUARDS[:4]:
                claims.extend([
                    ("S", 2, -1, guard, op, obs+"A0x", obs+"A2x"),
                    ("S", 3, -1, guard, op, obs+"A2x", obs+"A1x"),
                    ("T", 0, 2, guard, op, obs+"B2x", obs+"A1x"),
                    ("T", 1, 3, guard, op, obs+"A2x", obs+"B1x"),
                ])
            for claim in claims:
                result = json.loads(json.dumps(proof.produce(claim, tables)))
                if result["kind"] == "proof":
                    self.assertTrue(proof.verify(claim, tables, result["certificate"]), claim)
                    for x in range(8):
                        for y in (range(8) if claim[0] == "P" else [x]):
                            if premise(guard, x, y):
                                self.assertTrue(OPS[op](*terms(claim, tables, x, y)), (claim, x, y))
                else:
                    self.assertEqual(result["kind"], "counterexample", claim)
                    x, y = result["x"], result["y"]
                    if claim[0] != "P":
                        self.assertEqual(x, y)
                    self.assertTrue(premise(guard, x, y), claim)
                    self.assertFalse(OPS[op](*terms(claim, tables, x, y)), claim)
                    self.assertFalse(proof.verify(claim, tables, full_invariant(claim, tables)), claim)


if __name__ == "__main__":
    unittest.main()
