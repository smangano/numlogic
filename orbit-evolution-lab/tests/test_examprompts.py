"""Verify the exact public interface and the boundary of repair feedback."""
import json
import unittest

from oel import examprompts as prompts, weighted_kernel


class Prompts(unittest.TestCase):
    def test_review_examples(self):
        examples = prompts.examples()
        self.assertEqual(examples, prompts.examples())
        self.assertEqual(set(examples), {"initial", "repair", "feedback", "finder"})
        for kind, item in examples.items():
            self.assertEqual(set(item), {"instructions", "input"})
            self.assertNotRegex(" ".join(item.values()).lower(),
                                r"reader|potential|weight|pricing|price|all.zero|pilot|"
                                r"certificate family|reserve|feedback arm|orbit|\.lean|github|oel")
            if kind != "finder":
                for key in ("check", "proof", "obligations"):
                    self.assertIn(f'"{key}"', item["instructions"])
                self.assertIn("∀ c d, check c d = true → ∀ x : Nat, ∃ b : Nat, ∀ t : Nat, run c x t ≤ b",
                              item["instructions"])
                self.assertNotIn("ExamLP", str(item))
        self.assertEqual(examples["initial"], prompts.rule(1, 24000))
        self.assertIn("Unknown identifier", examples["repair"]["input"])
        self.assertNotIn("Unknown identifier", examples["feedback"]["input"])
        self.assertNotIn("proposedProof", examples["finder"]["input"])

    def test_definitions_match_the_public_core(self):
        # Use the same pinned, example-free interface as the examiner.
        source = weighted_kernel._core("SmallMachineSlow").decode()
        scanner = prompts.rule(1, 24000)["input"]
        body = scanner[scanner.index("abbrev State"):]
        definitions, lemmas = body.split("Available elementary lemmas\n")
        for block in definitions.strip().split("\n\n"):
            self.assertIn(block, source)
            self.assertIn(block, prompts.finder("f")["input"])
        lemmas = lemmas.split("\n\nTurn ")[0]
        for signature in lemmas.removeprefix("theorem ").split("\ntheorem "):
            parts = signature.split(".", 1)
            if signature.startswith("SmallMachine"):
                lib, signature = parts
                module = weighted_kernel._core(lib).decode()
            else:
                module = source
            self.assertIn("theorem " + signature + " := by", module)

    def test_previous_projection(self):
        draft = dict(check="checkExpr", proof="mySource", obligations=["stillNeeded"],
                     data=[[12345]], code=99999, extra="hidden")
        prev = dict(rule=draft, status="rejected", code=54321, finder="priorFinder",
                    cases=[{"reason": "secret"}], reason=(
                        "submission.proof:2:3: error: Unknown identifier missingLemma\n"
                        "Unsolved goals\n⊢ run c x t ≤ bound\n"
                        "/tmp/repo/hidden:2:1\nhttps://host/hidden\n"
                        "host/Candidate.lean:2:1\n"
                        "code=12345\nrows=[[0, 0], [1, 0]]\n"
                        "⊢ Submitted.check 17 witness = true\n⊢ run 0 x t ≤ bound"))
        text = prompts.rule(2, 21000, previous=prev)["input"]
        feedback = json.loads(text.split("Previous draft in this attempt\n")[-1])
        self.assertEqual(feedback, dict(status="rejected", check="checkExpr", proof="mySource",
                                        obligations=["stillNeeded"], compiler=(
                                            "submission.proof:2:3: error: Unknown identifier missingLemma\n"
                                            "Unsolved goals\n⊢ run c x t ≤ bound")))
        older = prompts.rule(1, 24000, history=[prev])["input"]
        history = json.loads(older.split("Earlier attempt\n")[-1])
        self.assertEqual(history, dict(status="rejected", check="checkExpr", proof="mySource",
                                       obligations=["stillNeeded"], finder="priorFinder"))
        for status in ("malformed", "incomplete", "unknown detail"):
            prompt = prompts.rule(2, 500, previous=dict(rule=None, status=status, reason="never forward"))
            self.assertNotIn("never forward", prompt["input"])
            self.assertNotIn("unknown detail", prompt["input"])

    def test_keep_driver_history_count_and_order(self):
        older = [dict(status="miss", rule=dict(check="λ"*4000, proof="p"*8000),
                      finder="old-"+str(i)+"-"+"q"*9000) for i in range(3)]
        text = prompts.rule(1, 24000, history=older)
        self.assertEqual(text["input"].count("Earlier attempt\n"), 3)
        self.assertLess(text["input"].index("old-0-"), text["input"].index("old-2-"))
        self.assertIn("[omitted]", text["input"])
        self.assertNotIn("�", text["input"])
        self.assertEqual(prompts.rule(1, 24000, history=None), prompts.rule(1, 24000))

    def test_finder_receives_unabridged_check_and_no_proof(self):
        check = "fun c d => " + "X"*40000
        item = prompts.finder(check)
        self.assertTrue(item["input"].endswith(check))
        self.assertIn("ExamLP.solve", item["instructions"])
        self.assertIn("def search (rows : List (List Nat)) : Option (List (List Int))", item["instructions"])
        for invalid in (None, {}, " ", 0):
            with self.assertRaises(ValueError):
                prompts.finder(invalid)

    def test_limits(self):
        for t, b in [(0, 1), (True, 1), (5, 1), (1, 0), (1, 24001), (1, 12.5)]:
            with self.assertRaises(ValueError):
                prompts.rule(t, b)
