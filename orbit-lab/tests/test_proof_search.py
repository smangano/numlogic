"""M10 proof labels, including pinned Lean replay when Lean is installed."""

from hashlib import sha256
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from orbitlab import proof_search as backend


class ProofSearchTests(unittest.TestCase):
    def test_width_and_grids(self):
        self.assertTrue(backend.width_pass(1704))
        for code in (1710, 2457, 2574):
            self.assertFalse(backend.width_pass(code))
        self.assertEqual([p["depth"] for p in backend._grid("C")], [1, 3, 5])
        keys = [(p["j"], p["k"], len(p["weights"]), tuple(p["weights"]))
                for p in backend._grid("P")]
        self.assertEqual(keys, sorted(set(keys)))
        self.assertEqual(len(keys), 540)
        self.assertEqual(keys[96], (0, 2, 2, (3, 1)))
        self.assertEqual(keys[159], (0, 2, 4, (3, 1, 3, 1)))
        self.assertEqual(keys[-1], (2, 2, 4, (3, 3, 3, 3)))
        _, c, p = backend._scripts()
        self.assertFalse(hasattr(c, "DEPTH"))
        self.assertFalse(hasattr(p, "RULES"))

    def test_exhaustion_distinct_from_timeout_and_error(self):
        for code, method, count in ((2457, "C", 3), (1710, "C", 3), (2574, "P", 540)):
            result = backend.search(code, method, Path.cwd(), 10)
            self.assertEqual((result["status"], result["tried"]), ("exhausted", count))
        early = backend.search(2574, "C", Path.cwd(), 0)
        self.assertEqual((early["status"], early["tried"]), ("timeout", 0))
        with patch.object(backend._scripts()[1], "make", side_effect=ValueError("bad input")):
            failed = backend.search(2574, "C", Path.cwd(), 10)
        self.assertEqual(failed["status"], "error")
        self.assertIn("bad input", failed["error"])

    def test_late_checker_never_scores(self):
        with patch.object(backend, "_kernel") as kernel, \
                patch.object(backend, "_cpu", side_effect=[0, 0.1, 1.1]):
            kernel.work = Path.cwd()
            kernel.check.return_value = {"proof": "late.lean"}
            late = backend.search(2574, "C", Path.cwd(), 1)
        self.assertEqual(late["status"], "timeout")
        self.assertNotIn("proof", late)

    def test_axiom_audit_rejects_mismatched_claims(self):
        for report in ("", "'wrong' depends on axioms: [propext]",
                       "'cyclesC2574' depends on axioms: [sorryAx]"):
            with self.assertRaises(ValueError):
                backend._axioms("cyclesC2574", report)


@unittest.skipUnless(shutil.which("lean"), "requires repository Lean toolchain")
class ProofReplayTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.work = Path(tmp.name) / "job with spaces"
        cls.addClassCleanup(backend.close)
        cls.setup_info = backend.prepare(cls.work)

    def test_real_witnesses_and_repeated_calls(self):
        self.assertEqual(self.setup_info["toolchain"], backend._PIN.read_text().strip())
        for code, method, count in ((2574, "C", 1), (2457, "P", 4), (1710, "P", 97)):
            historical = backend.control(code, self.work, 30)
            self.assertEqual(historical["status"], "checked", historical)
            first = backend.search(code, method, self.work, 30)
            self.assertEqual(first["status"], "checked", first)
            self.assertEqual(first["tried"], count)
            for result in (historical, first):
                proof = (self.work / result["proof"]).read_bytes()
                self.assertEqual(sha256(proof).hexdigest(), result["sha256"])
                statement = f"theorem cycles{method}{code} : SmallMachineBound.Cycles {code}"
                self.assertIn(statement.encode(), proof)
                self.assertLessEqual(set(result["axioms"]), backend._AXIOMS)
            if code == 1710:
                self.assertEqual(historical["tried"], 160)
                self.assertNotEqual(first["sha256"], historical["sha256"])
            else:
                self.assertEqual(first["sha256"], historical["sha256"])

    def test_lean_rejects_invalid_terminal_credit(self):
        rows, nodes = backend._candidate(2574, {"depth": 1})
        invalid = [(x, y, 0) for x, y, _ in rows], nodes
        with patch.object(backend, "_candidate", return_value=invalid):
            bad = backend.search(2574, "C", self.work, 30)
        self.assertEqual(bad["status"], "error", bad)
        self.assertIn("error", bad["error"])
        self.assertNotIn("proof", bad)
