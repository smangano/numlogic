"""Pre-review controls use known results only. No discovery scanner is searched."""

from copy import deepcopy
import unittest

from explorations.composition import leaf_proofs, plan, public_examples, reroot
from oel import driver
from oel.scanner import table, tick
from run_controls import scan


class CompositionTests(unittest.TestCase):
    def test_compare_direct_and_composed(self):
        cases = list(public_examples())
        self.assertEqual([(c["source"], c["target"], c["composed"], c["direct"])
                          for c in cases], [(28922, 321, 1, 1), (13377, 10257, 4, 4),
                                           (13173, 25803, 2, 2), (20918, 31203, 0, 0)])
        self.assertFalse(any(c["additional"] for c in cases))

    def test_factored_search_preserves_complete_leaf_set(self):
        for source in (28922, 13377, 13173, 20918):
            rows = reroot(scan.transitions(source))
            self.assertEqual(list(leaf_proofs(rows, factor=True)), list(leaf_proofs(rows)))

    def test_unrelated_success_cannot_complete_the_proof(self):
        sources = [scan.transitions(c) for c in (13173, 28922)]
        first, second = plan(sources)
        edge, status, _, proofs = first
        self.assertEqual(status["verdict"], "conditional")
        self.assertEqual(driver.check(edge["candidate"], edge)["verdict"], "conditional")
        self.assertEqual(driver.check(edge["candidate"], edge, [proofs[0]])["verdict"], "verified")
        self.assertEqual(driver.check(edge["candidate"], edge, [second[3][0]])["verdict"], "invalid")
        # Even a known equal-tick alias is not the dependency named by this edge.
        alias = next(leaf_proofs(scan.transitions(17262)))
        self.assertEqual(driver.check(edge["candidate"], edge, [alias])["verdict"], "invalid")
        damaged = deepcopy(second[3][0])
        damaged["body"]["terminal"]["edges"][0] = [-1, -1]
        self.assertEqual(driver.check(second[0]["candidate"], second[0], [damaged])["verdict"], "invalid")

    def test_odd_input_blocks_a_false_transfer(self):
        source = scan.transitions(20918)
        edge, result, partners, chains = next(plan([source]))
        target = edge["candidate"]["args"]["target"]
        self.assertEqual(len(partners), 10)
        self.assertEqual(result["verdict"], "refuted")
        self.assertEqual(result["trace"], ["1", "2"])
        self.assertNotEqual(tick(table(source), 1)//2, tick(table(target), 0))
        self.assertEqual(chains, [])
        self.assertEqual(driver.check(edge["candidate"], edge, [partners[0]])["verdict"], "invalid")
