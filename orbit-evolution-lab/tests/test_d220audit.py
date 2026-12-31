"""Regression for the bound proposition from Claude's D2.19 review."""

import unittest

from oel import d219
from oel.d217controls import lemma


def program():
    # The target of 'fact' is itself a local variable. The arithmetic
    # replacement probe must keep that variable in scope, even on a miss.
    identity = lemma("fact", [["p", "Prop"], ["h", "p"]], "p", [["exact", "h"]])
    growth = lemma("growth", [["x", "Nat"]], "x<=x+1", [["omega"]])
    return dict(kind="proof", defs=[], lemmas=[identity, growth], assuming="target",
                proof=[["intro", "h"], ["have", "idle", "growth(0)"],
                       ["exact", "fact(target,h)"]])


class Audit(unittest.TestCase):
    def test_local_proposition_keeps_the_audit_running(self):
        result = d219.submit({"goal": "clock"}, program())
        self.assertEqual(result["audit"]["replacements"], {"fact": "miss", "growth": "proved"})
        self.assertEqual(result["status"], "partial")
        self.assertFalse(result["coverage"])
        self.assertEqual([o["status"] for o in result["obligations"]], ["open"])
        self.assertEqual({d["name"]: d["status"] for d in result["deletions"]},
                         {"fact": "breaks", "growth": "survives"})

    def test_invalid_proof_is_still_rejected_before_the_audit(self):
        proposal = program()
        proposal["lemmas"][0]["proof"] = [["exact", "trivial"]]
        result = d219.submit({"goal": "clock"}, proposal)
        self.assertEqual(result["status"], "rejected")
        self.assertNotIn("audit", result)
        self.assertFalse(result["coverage"])
