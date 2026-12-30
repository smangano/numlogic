"""Failure links compare like measurements and do not issue verdicts."""

from copy import deepcopy
import unittest

import d2
from oel import d2proof, d2response
from oel.__main__ import read


def change(claim, op):
    result = deepcopy(claim)
    result["law"]["body"][0] = op
    return result


def event(claim):
    packet = d2proof.propose(claim)
    word = packet["kind"] == "word"
    return dict(seq=4, kind="attempt", goal="word", claim=claim, program=claim["law"],
                status="refuted" if word else "open", failed=packet.get("failed"),
                witness={"word": packet["word"][:]} if word else None, packet=packet)


class ResponseTests(unittest.TestCase):
    def setUp(self):
        self.law = read(d2.EXAMPLES / "law.json")
        self.old = event(change(self.law, "eq"))

    def test_word_link_and_counterexample_scope(self):
        link = d2response.check(self.old, self.law)
        self.assertEqual(d2response.suggest(self.old), self.law)
        self.assertEqual(self.old["claim"]["law"]["body"][0], "eq")
        self.assertEqual(link, {"seq": 4, "kind": "word", "word": [False], "from": "eq",
                                "to": "le", "left": 0, "right": 1, "passed": True})
        link["word"].clear()
        self.assertEqual(self.old["packet"]["word"], [False])
        # Strict order repairs the witness, but fails on the empty word.
        strict = change(self.law, "lt")
        self.assertTrue(d2response.check(self.old, strict)["passed"])
        self.assertEqual(d2proof.propose(strict)["word"], [])
        self.assertEqual(d2response.check(event(strict), self.law)["word"], [])

    def test_failed_response_and_nonminimal_witness(self):
        flipped = deepcopy(self.law)
        body = flipped["law"]["body"]
        body[1], body[2] = body[2], body[1]
        old = event(change(flipped, "eq"))
        with self.assertRaisesRegex(ValueError, "no alternative"):
            d2response.suggest(old)
        old["packet"]["word"] = old["witness"]["word"] = [False, True]
        link = d2response.check(old, flipped)
        self.assertEqual((link["left"], link["right"], link["passed"]), (3, 1, False))

    def test_reject_unrelated_edits(self):
        scanner = read(d2.EXAMPLES / "claim.json")
        changed = deepcopy(self.law)
        changed["law"]["defs"][0]["body"][1][1] = 3
        new_seed = deepcopy(self.law)
        new_seed["law"]["body"][1][2] = ["int", 7]
        switched = deepcopy(self.law)
        switched["law"]["body"][1:] = reversed(switched["law"]["body"][1:])
        for new in (None, scanner, self.old["claim"], changed, new_seed, switched,
                    {"law": {"body": ["bool", True], "defs": []}}):
            with self.assertRaises(ValueError):
                d2response.check(self.old, new)

    def test_reject_prior_forgery(self):
        true_on_word = deepcopy(self.old)
        true_on_word["witness"]["word"] = true_on_word["packet"]["word"] = [True]
        for bad in (None, {}, true_on_word, dict(self.old, seq=True), dict(self.old, status="proved"),
                    dict(self.old, kind="composition"), dict(self.old, goal="deadline"),
                    dict(self.old, program=self.law["law"]), dict(self.old, witness={"word": [0]}),
                    dict(self.old, packet=d2proof.propose(self.law))):
            with self.assertRaises(ValueError):
                d2response.check(bad, self.law)

    def test_reproduce_closure_failure_and_test_new_invariant(self):
        # Both registers remain zero. Negation preserves equality but reverses order.
        claim = deepcopy(self.law)
        for step in claim["law"]["defs"][1:]:
            step["body"] = ["sub", ["int", 0], ["var", "u"]]
        old = event(claim)
        new = change(claim, "eq")
        self.assertEqual(d2response.suggest(old), new)
        self.assertEqual(d2response.check(old, new),
                         {"seq": 4, "kind": "closure", "from": "le", "to": "eq", "passed": True})
        self.assertFalse(d2response.check(old, change(claim, "lt"))["passed"])
        for bad in (dict(old, packet=dict(old["packet"], reason="overwrite")),
                    dict(old, failed="expression"), dict(old, witness={"word": []})):
            with self.assertRaises(ValueError):
                d2response.check(bad, new)
