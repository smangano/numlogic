"""D2.4 checks of the typed boundary, word semantics and native Lean replay."""
from copy import deepcopy
import unittest
from unittest.mock import patch

from oel import d24lang, d24lean, d2lean


def proof(*clauses, aux=None):
    return {"candidate": {"aux": [0, 0, 0] if aux is None else aux, "clauses": list(clauses)}}


BASIC = dict(name="basic", start=[0, 0, 3],
             rows=[[0, [2, 0, 1], [0, 2, 0]], [0, [2, 0, 0], [0, 2, 1]]]*2)
ODD = proof([-1, -1, 1, 0, 2, 1])
MIRROR = dict(name="mirror", start=[0, 0, 0],
              rows=[[0, [1, 0, 1], [0, 1, 1]], [0, [0, 1, 0], [1, 0, 0]]]*2)
COUNT = proof([-1, 1, 0, -1, 0, 0], [-1, 0, -1, 1, 0, 0], aux=[1, 1, 0])
# Zero alternately builds up a unit of slack and consumes it. A one idles.
PENDING = dict(name="pending", start=[0, 0, 0], rows=[
    [1, [1, 0, 0], [0, 1, 1]], [0, [1, 0, 0], [0, 1, 0]],
    [0, [1, 0, 1], [0, 1, 0]], [1, [1, 0, 0], [0, 1, 0]]])
SLACK = proof([1, -1, 1, 0, 0, 1])


class Lean(unittest.TestCase):
    def test_all_words_and_concrete_refutations(self):
        inc = dict(name="increment", start=[0, 0, 15],
                   rows=[[0, [1, 0, 1], [0, 1, 0]], [0, [1, 0, 0], [0, 1, 0]]]*2)
        identity = dict(name="identity", start=[0, -1, 0],
                        rows=[[0, [1, 0, 0], [0, 1, 0]]]*4)
        requests = [(BASIC, ODD), (MIRROR, COUNT), (PENDING, SLACK), (identity, proof()),
                    (BASIC, proof([-1, -1, 1, 0, 0, 1])),
                    (dict(PENDING, start=[1, 0, 0]), {"word": [1, 0]}),
                    (dict(BASIC, start=[0, 1, -2]), {"word": []}),
                    (inc, {"word": [0]*16})]
        # No call into the simulation or search machinery can give credit.
        with patch.object(d24lang, "advance", side_effect=AssertionError), \
                patch.object(d24lang, "holds", side_effect=AssertionError):
            source, verdicts = d24lean.replay(requests)
        self.assertEqual(verdicts, ["proved"]*5 + ["refuted"]*3)
        self.assertEqual(source.count("fold_induction initial preserved x"), 5)
        self.assertEqual(source.count("theorem result (x : Bits) : "
                                      "(x.foldl tick start).2.1 ≤ (x.foldl tick start).2.2"), 5)
        self.assertIn("def witness : Bits := [true, false]", source)
        self.assertEqual(len(d24lean.render(requests)[1]), 5*4 + 3*2)

    def test_reject_invalid_induction_or_false_witness(self):
        for task, ev in [
                (BASIC, proof()),  # The original order fails to be inductive.
                (BASIC, proof([-1, -1, 1, 0, 2, 0])),  # Wrong modulus at start.
                (PENDING, proof([0, -1, 1, 0, 0, 1])),  # Wrong guard.
                (MIRROR, proof(*COUNT["candidate"]["clauses"], aux=[1, 0, 1])),
                (PENDING, {"word": [1, 0]})]:
            with self.subTest(evidence=ev), self.assertRaisesRegex(ValueError, "Lean rejected"):
                d24lean.replay([(task, ev)])

    def test_never_emit_untrusted_text_or_malformed_numbers(self):
        named = dict(BASIC, name="inert name end D24Trial0 axiom forged : False")
        self.assertEqual(d24lean.render([(named, ODD)]), d24lean.render([(BASIC, ODD)]))
        bad = deepcopy(BASIC)
        bad["rows"][1][1][0] = "1 sorry"
        with patch.object(d2lean, "_check_generated", side_effect=AssertionError):
            for requests in [None, [], [(BASIC, ODD)]*9, [BASIC], [(bad, ODD)], [(BASIC, None)],
                             [(dict(BASIC, start=[False, 0, 3]), ODD)],
                             [(BASIC, dict(ODD, source="import Foo"))],
                             [(BASIC, dict(ODD, word=[]))],
                             [(BASIC, {"word": [True]})], [(BASIC, {"word": [0]*17})],
                             [(BASIC, proof([-1, -1, True, 0, 0, 1]))],
                             [(BASIC, proof([-1, -1, 1, 0, 2, 2]))],
                             [(BASIC, proof(aux=[0, 0, "1"]))]]:
                with self.subTest(requests=requests), self.assertRaises(ValueError):
                    d24lean.replay(requests)

    def test_audit_failure_is_not_a_verdict(self):
        with patch.object(d2lean, "_check_generated", side_effect=RuntimeError("unexpected axioms")):
            with self.assertRaisesRegex(RuntimeError, "unexpected axioms"):
                d24lean.replay([(BASIC, ODD)])
