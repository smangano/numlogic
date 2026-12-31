"""Candidate deletion semantics. The driver tests the separate Lean verdict."""

from copy import deepcopy
import unittest

from oel import d217lang, d218, d219cut
from oel.d217controls import lemma


def sample(*steps, name="dropMe"):
    return dict(kind="proof", defs=[], lemmas=[lemma(name, [], "True", [["exact", "trivial"]])],
                proof=list(steps))


class Cut(unittest.TestCase):
    def test_315_idle_have_and_decoy(self):
        _, _, _, bridge, _ = next(d218.examples())
        p = deepcopy(bridge)
        p["lemmas"].append(lemma("discovery", [["x", "Nat"]], "run(code,x,0)==x", [["rfl"]]))
        self.assertEqual(d219cut.cut(p, "discovery"), (bridge, 0))
        p["proof"].insert(0, ["have", "idle", "discovery(0)"])
        snapshot = deepcopy(p)
        reduced, n = d219cut.cut(p, "discovery")
        self.assertEqual((reduced, n), (bridge, 1))
        self.assertEqual(p, snapshot)
        reduced["using"]["reader"][0] = None
        self.assertEqual(p, snapshot)

    def test_every_public_cut_is_compilable_and_preserves_all_other_claims(self):
        for key, _, task, p, _ in d218.examples():
            old = deepcopy(p)
            for chosen in p["lemmas"]:
                with self.subTest(case=key, name=chosen["name"]):
                    reduced, _ = d219cut.cut(p, chosen["name"])
                    d217lang.compile_proof(reduced, scanner=task["goal"] != "clock", credit=True)
                    remaining = [d for d in p["lemmas"] if d["name"] != chosen["name"]]
                    self.assertEqual(len(remaining), len(reduced["lemmas"]))
                    for before, after in zip(remaining, reduced["lemmas"]):
                        self.assertEqual(before, dict(after, proof=before["proof"]))
                    self.assertEqual(p, dict(reduced, proof=p["proof"], lemmas=p["lemmas"]))
            self.assertEqual(p, old)

    def test_cascade_across_have_obtain_and_targeted_rewrite(self):
        p = sample(["have", "a", "pair(dropMe,dropMe)"], ["obtain", ["b", "c"], "a"],
                   ["have", "z", "b"], ["rw_at", "c", "Nat.zero_add"],
                   ["have", "h", "True", [["exact", "z"]]], ["exact", "h"])
        q, n = d219cut.cut(p, "dropMe")
        self.assertEqual(n, 7)
        self.assertEqual(q["proof"], [["assumption"]])

    def test_independent_rewrite_rules_and_qualified_names(self):
        p = sample(["have", "other", "trivial"],
                   ["rw_at", "other", "-dropMe(1)", "dropMeToo(1)", "Nat.zero_add"],
                   ["simp", "dropMe", "-Nat.mul_comm"], ["unfold", "dropMe"],
                   ["exact", "allN(lambda j: dropMe(j))"])
        q, n = d219cut.cut(p, "dropMe")
        self.assertEqual(n, 2)
        self.assertEqual(q["proof"], [p["proof"][0], ["rw_at", "other", "dropMeToo(1)", "Nat.zero_add"],
                                     ["simp", "-Nat.mul_comm"]])
        q, n = d219cut.cut(sample(["exact", "Eq.refl(0)"], name="Eq"), "Eq")
        self.assertEqual((q["proof"], n), ([["exact", "Eq.refl(0)"]], 0))

    def test_nested_scopes_do_not_leak_even_with_shared_python_lists(self):
        # One proof generator can reuse a block on different branches.
        shared = ["cases", "hh", "True", [["exact", "t"]], [["exact", "trivial"]]]
        p = sample(["cases", "h", "True", [["have", "t", "dropMe"], shared],
                    [["have", "t", "trivial"], shared]])
        q, n = d219cut.cut(p, "dropMe")
        self.assertEqual(n, 2)
        left, right = q["proof"][0][3:]
        self.assertEqual(left[0][3], [["assumption"]])
        self.assertEqual(right, [["have", "t", "trivial"], shared])
        self.assertEqual(shared[3], [["exact", "t"]])

    def test_induct_strong_and_removed_branches(self):
        p = sample(["intro", "x"],
                   ["induct", "x", "y", "ih", [["exact", "dropMe"]], [["exact", "ih"]]],
                   ["strong", "x", "y", "ih", None, [["exact", "dropMe"]]],
                   ["split", "dropMe(x)", "h", [["left"], ["exact", "h"]], [["exact", "h"]]])
        q, n = d219cut.cut(p, "dropMe")
        self.assertEqual(n, 6)
        self.assertEqual(q["proof"], [
            ["intro", "x"],
            ["induct", "x", "y", "ih", [["assumption"]], [["exact", "ih"]]],
            ["strong", "x", "y", "ih", None, [["assumption"]]]])

    def test_earlier_binder_same_spelling_is_unrelated(self):
        p = sample(["exact", "earlier"])
        p["lemmas"].insert(0, lemma("earlier", [["dropMe", "True"]], "True", [["exact", "dropMe"]]))
        p["assuming"] = "True"
        reduced, n = d219cut.cut(p, "dropMe")
        self.assertEqual(n, 0)
        self.assertEqual(reduced["lemmas"], p["lemmas"][:1])
        self.assertEqual(reduced["assuming"], p["assuming"])

    def test_reject_cuts_that_would_change_another_statement_or_premise(self):
        p = sample(["assumption"])
        for bad_name in ("accepted", "pending", "invented", None):
            with self.assertRaises(ValueError):
                d219cut.cut(p, bad_name)
        with self.assertRaisesRegex(ValueError, "premise"):
            d219cut.cut(dict(p, assuming="dropMe==dropMe"), "dropMe")
        for params, ty in (([["h", "dropMe==dropMe"]], "True"), ([], "dropMe==dropMe")):
            later = lemma("later", params, ty, [["rfl"]])
            with self.assertRaisesRegex(ValueError, "signature"):
                d219cut.cut(dict(p, lemmas=p["lemmas"]+[later]), "dropMe")
        with self.assertRaisesRegex(ValueError, "unsupported"):
            d219cut.cut(sample(["futureOperation"]), "dropMe")


if __name__ == "__main__":
    unittest.main()
