"""A checked strict induction can discharge its exact weak counterpart."""
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import d2
from oel import d2audit, d2compose, d2journal, d2lean, d2memory, d2proof


def law(op="lt", left=-1, right=0):
    defs = [dict(name=name, params=[["u", "int"], ["b", "bool"]],
                 body=["add", ["mul", ["int", 2], ["var", "u"]], ["int", digit]])
            for name, digit in (("fill", 1), ("zero", 0))]
    return {"law": {"defs": defs, "body": [op, ["fold", ["input"], ["int", left], "fill"],
                                           ["fold", ["input"], ["int", right], "zero"]]}}


META = {"title": "Induction", "origin": "test"}


def changed(snapshot, **changes):
    # Recompute all digests so an altered dependency reaches structural checking.
    out = deepcopy(snapshot)
    event = out["events"][-1]
    event.update(changes)
    event["artifact"] = d2journal.digest({k: event[k] for k in d2journal.CONTENT})
    event["id"] = out["head"] = d2journal.digest(
        {k: v for k, v in event.items() if k not in d2journal.CONTENT and k != "id"})
    return out


class Weakening(unittest.TestCase):
    def test_strict_premise_and_consequence_are_both_audited(self):
        packet = d2proof.propose(law())
        self.assertEqual(d2proof.propose(law("le"))["kind"], "open")
        preview = d2compose.weaken_conclusion(packet)
        self.assertEqual(preview, law("le"))
        preview["law"]["defs"].clear()
        with patch.object(d2proof, "propose", side_effect=AssertionError):
            claim, source, targets = d2compose.render_weaken(packet)
        self.assertEqual((claim, packet["claim"]), (law("le"), law()))
        self.assertEqual(targets, ["D2Trial0.result", "D2Weakening.result"])
        self.assertEqual(source.count("apply fold_induction"), 1)
        self.assertIn("x.foldl D2Trial0.left (-1) ≤ x.foldl D2Trial0.right (0)", source)
        self.assertIn("Int.le_of_lt (D2Trial0.result x)", source)

    def test_strict_premise_must_be_true_even_when_consequence_holds(self):
        packet = d2proof.propose(law())
        # Both folds below are identical, so ≤ holds but < does not.
        bad = law("lt", 0, 0)
        bad["law"]["body"][1][3] = "zero"
        forged = dict(packet, claim=bad)
        with self.assertRaisesRegex(ValueError, "Lean rejected"):
            d2compose.weaken(forged)
        for p in (None, dict(packet, claim=law("le")), dict(packet, claim=law("eq")),
                  dict(packet, source="untrusted"), d2proof.propose(law("lt", 0, 0))):
            with self.assertRaises(ValueError):
                d2compose.weaken(p)

    def test_cli_restart_replay_and_link_integrity(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "history.sqlite"
            d2journal.initialize(path)
            with d2memory.Memory(path) as mem:
                self.assertEqual(mem.attempt(law("le"), **META)["status"], "open")
                self.assertEqual(mem.attempt(law(), **META)["status"], "proved")
                self.assertEqual(mem.weaken(1, **META)["status"], "rejected")
                with patch.object(d2lean, "_check_generated", side_effect=RuntimeError("missing")):
                    failed = mem.weaken(2, **META)
                self.assertEqual((failed["status"], failed["premises"]), ("error", []))
            run = subprocess.run([sys.executable, "-B", "-S", d2.__file__, "memory", "weaken",
                                  str(path), "2", "--title", "Use induction", "--origin", "test"],
                                 capture_output=True, text=True, cwd=tmp)
            self.assertEqual(run.returncode, 0, run.stderr)
            self.assertEqual(json.loads(run.stdout)["premises"], [2])
            with d2memory.Memory(path) as mem:
                snap = mem.snapshot()
                self.assertEqual(mem.weaken(5, **META)["status"], "rejected")
        event = snap["events"][-1]
        self.assertEqual((event["kind"], event["claim"]), ("weakening", law("le")))
        self.assertEqual(d2audit.verify(snap, replay=True)["replayed"], [2, 5])
        for change in (dict(premises=[]), dict(requested=[1]), dict(premises=[1], requested=[1]),
                       dict(requested=[2, 2]), dict(requested=[True]), dict(kind="composition"),
                       dict(source="untrusted"), dict(premises=[5], requested=[5])):
            with self.subTest(change=change), self.assertRaises(ValueError):
                d2audit.verify(changed(snap, **change))
        reversed_folds = law("le")
        body = reversed_folds["law"]["body"]
        body[1], body[2] = body[2], body[1]
        for target in (law("le", -1, 1), law("le", -2, 0), law(), law("eq"), reversed_folds):
            with self.subTest(target=target), self.assertRaisesRegex(ValueError, "wrong derived claim"):
                d2audit.verify(changed(snap, claim=target, program=target["law"]))
