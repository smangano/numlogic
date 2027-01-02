"""Verify the exact public interface and the boundary of repair feedback."""
import json
import unittest

from oel import examprompts as prompts, weighted_kernel


class Prompts(unittest.TestCase):
    def test_named_lean_error_past_line_99(self):
        line = "submission.proof:134:102: error(lean.unknownIdentifier): Unknown identifier x"
        self.assertEqual(prompts._diagnostics(line), line)

    def test_review_examples(self):
        examples = prompts.examples()
        self.assertEqual(examples, prompts.examples())
        self.assertEqual(set(examples), {"initial", "repair", "feedback", "finder", "finderRepair"})
        for kind, item in examples.items():
            self.assertEqual(set(item), {"instructions", "input"})
            self.assertNotRegex(" ".join(item.values()).lower(),
                                r"reader|potential|weight|pricing|price|all.zero|pilot|"
                                r"certificate family|reserve|feedback arm|orbit|\.lean|github|oel")
            if not kind.startswith("finder"):
                for key in ("check", "proof", "obligations"):
                    self.assertIn(f'"{key}"', item["instructions"])
                self.assertIn("∀ c d, check c d = true → ∀ x : Nat, ∃ b : Nat, ∀ t : Nat, run c x t ≤ b",
                              item["instructions"])
                self.assertNotIn("ExamLP", str(item))
                self.assertNotIn("SmallMachinePump", item["instructions"])
                self.assertNotIn("SmallMachineGrowth", item["instructions"])
                self.assertIn("first version Lean accepts is final", item["instructions"])
                self.assertIn("available error messages", item["instructions"])
        self.assertEqual(examples["initial"], prompts.rule(1, 24000))
        self.assertIn("Unknown identifier", examples["repair"]["input"])
        self.assertNotIn("Unknown identifier", examples["feedback"]["input"])
        self.assertIn("Unknown identifier", examples["finderRepair"]["input"])
        for kind in ("finder", "finderRepair"):
            self.assertNotIn("proposedProof", examples[kind]["input"])
        for kind, remaining, cap in (("initial", 24000, 12000), ("repair", 22500, 22500),
                                    ("finder", 8000, 4000), ("finderRepair", 7100, 7100)):
            self.assertIn(f"is {remaining} tokens. This turn permits at most {cap} tokens.",
                          examples[kind]["input"])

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
        prev = dict(rule=draft, status="rejected", code=54321, finder="def search := ExamLP.solve",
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
                                       obligations=["stillNeeded"]))
        self.assertNotIn("ExamLP", older)
        for status in ("malformed", "unknown detail"):
            prompt = prompts.rule(2, 500, previous=dict(rule=None, status=status, reason="never forward"))
            self.assertNotIn("never forward", prompt["input"])
            self.assertNotIn("unknown detail", prompt["input"])

    def test_warmup_changes_only_objective_and_omits_cutoffs(self):
        warm, broad = prompts.examples(warmup=True), prompts.examples()
        for key in ("initial", "repair", "feedback"):
            self.assertIn("non-vacuous", warm[key]["instructions"])
            self.assertNotIn("unseen tables", warm[key]["instructions"])
            self.assertIn("as many unseen tables", broad[key]["instructions"])
            self.assertEqual(warm[key]["input"], broad[key]["input"])
            self.assertEqual(warm[key]["instructions"].split("\n\n")[1:],
                             broad[key]["instructions"].split("\n\n")[1:])
        for key in ("finder", "finderRepair"):
            self.assertEqual(warm[key], broad[key])
        partial = dict(status="incomplete", rule=dict(check="private"))
        self.assertEqual(prompts.rule(1, 24000, history=[partial]), broad["initial"])
        with self.assertRaises(ValueError):
            prompts.rule(2, 12000, previous=partial)

    def test_long_proofs_keep_positions_and_heartbeat_errors_only(self):
        public = [
            "submission.proof:135:8: error: Invalid `⟨...⟩` notation",
            "submission.proof:134:39: error: Tactic `rfl` failed: The left-hand side",
            "submission.check:1:241: error: Unknown identifier `f`",
            "submission.proof:1:5: error: maximum number of heartbeats (1000000) reached",
            "set_option maxHeartbeats 1000000",
            "heartbeat limit (1000000) reached",
        ]
        private = ["submission.proof:135:8: error: run 42390 x t",
                   "submission.proof:135:8: error: run 42390 heartbeats",
                   "submission.proof:101:1: error: /tmp/repo/secret",
                   "submission.proof:123:456: error: 1000000 heartbeats, 54321",
                   "submission.proof:123:456: error: table=3"]
        item = dict(status="rejected", reason="\n".join(public + private))
        self.assertEqual(prompts._draft(item, current=True)["compiler"].splitlines(), public)
        self.assertNotIn("compiler", prompts._draft(item, current=False))

    def test_finder_repair_projects_only_current_synthetic_diagnostics(self):
        error = "submission.finder:121:399: error: Unknown identifier `missing`"
        one = dict(status="rejected", source="def search := missing", proof="hiddenProof",
                   cases=[dict(data=[[42]])], reason=error + "\nrows=[[0,1]]\n/tmp/private.lean")
        check = "fun c d => " + "X"*40000
        request = prompts.finder(check, 2, 4600, previous=one)
        body = request["input"].split("Previous program in this attempt\n")[1]
        prior = json.loads(body.split("\n\nFrozen check")[0])
        self.assertEqual(prior, dict(status="rejected", source=one["source"], compiler=error))
        self.assertTrue(request["input"].endswith(check))
        req = prompts.finder(check, 2, 4100, previous=dict(one, status="malformed"))
        self.assertNotIn(error, req["input"])
        for turn, status in ((1, "rejected"), (2, "proved"), (2, "miss"), (2, "incomplete")):
            with self.assertRaises(ValueError):
                prompts.finder(check, turn, 4000, previous=dict(one, status=status))

    def test_keep_driver_history_count_and_order(self):
        older = [dict(status="miss", rule=dict(check="λ"*4000, proof="old-"+str(i)+"-"+"p"*8000),
                      finder="ExamLP.solve") for i in range(3)]
        text = prompts.rule(1, 24000, history=older)
        self.assertEqual(text["input"].count("Earlier attempt\n"), 3)
        self.assertLess(text["input"].index("old-0-"), text["input"].index("old-2-"))
        self.assertNotIn("ExamLP", str(text))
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
        for t, b in [(0, 1), (True, 1), (3, 1), (1, 0), (1, 8001), (1, 12.5)]:
            with self.assertRaises(ValueError):
                prompts.finder("f", t, b)
