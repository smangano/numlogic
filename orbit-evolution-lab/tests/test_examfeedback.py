"""Offline feedback comparison. No model, real submission execution or private tasks in quick CI."""
from copy import deepcopy
from hashlib import sha256
import os
import unittest
from unittest.mock import Mock, patch

from oel import examfeedback as test, examiner as gate, scanner
from oel.examsandbox import ExamError, Runner

ROWS = [[0, 0], [1, 0], [2, 0], [0, 0], [0, 1], [0, 0]]


class Protocol(unittest.TestCase):
    def test_example(self):
        obj = dict(rows=ROWS, x=1, data=[], check="", proof="", obligations=[])
        ex, data = test.example(obj)
        self.assertEqual((ex["x"], ex["y"], data), (1, 2, []))
        self.assertEqual(test.d222tasks.rows(ex["code"]), ROWS)
        for bad in (dict(x=0), dict(x=True), dict(x=3), dict(x=2**63), dict(data=[[True]]),
                    dict(rows=[[0, 1]]*6), dict(rows=[[0, 0]]*6), dict(rows=ROWS[:-1])):
            with self.assertRaises(ExamError):
                test.example({**obj, **bad})
        with self.assertRaises(ExamError):
            gate.evidence(dict(code=ex["code"], data=[]))

    def test_host_failures(self):
        with self.assertRaises(ExamError) as reason:
            Runner._check(-6, "libc++: Failed to create thread")
        first = reason.exception
        for status in ("rejected", "miss", "resource"):
            action = Mock(side_effect=ExamError(status, "no retry"))
            with self.assertRaises(ExamError):
                test.retry(action, {})
            action.assert_called_once()
        log = {}
        self.assertEqual(test.retry(Mock(side_effect=[first, 12]), log), 12)
        self.assertEqual(log, {"retries": 1})
        twice = Mock(side_effect=first)
        with self.assertRaises(ExamError) as second:
            test.retry(twice, {})
        self.assertEqual(twice.call_count, 2)
        self.assertEqual(second.exception.status, "unavailable")

    def test_example_and_panel_isolation(self):
        case = dict(code=0, data=[])
        with (patch.object(test.search, "_find", return_value=case) as own,
              patch.object(test.search, "find") as public,
              patch.object(test, "_instance") as verify):
            with self.assertRaises(ValueError):
                test.attempt(None, None, b"", 27736, 0)
            own.assert_not_called()
            public.assert_not_called()
            verify.side_effect = ExamError("rejected", "false")
            self.assertEqual(test.attempt(None, None, b"", 0, 0)["status"], "rejected")
            verify.assert_called_once_with(None, 0, [])
            verify.side_effect = None
            own.side_effect = [ExamError("unavailable", "thread"), case]
            record = test.attempt(None, None, b"", 0, 0)
            self.assertEqual((record["status"], record["retries"]), ("proved", 1))
            public.side_effect = ExamError("unavailable", "thread")
            with self.assertRaises(ExamError):
                test.attempt(None, None, b"", test.prior.MAIN[0], 0)

    def test_cycle_witness(self):
        self.assertIsNone(test.wide_cycle(0))
        for c in test.prior.MAIN:
            xs = test.wide_cycle(c)
            table = scanner.table(test.d222tasks.rows(c))
            self.assertEqual(scanner.orbit(table, xs[0], len(xs)), xs + xs[:1])
            self.assertGreaterEqual(max(xs).bit_length() - min(xs).bit_length(), 2)

    def test_cycle_exclusions(self):
        # These are short, explicit obstructions to A2 even without invoking a finder.
        # Away from 40338, the least period has an odd divisor greater than one.
        examples = {5022: (31, 5), 28935: (63, 5), 13814: (9, 6),
                    40338: (1, 4), 13820: (4095, 14), 40554: (1, 5)}
        self.assertEqual(set(examples), set(test.prior.MAIN))
        for c, (x, p) in examples.items():
            table = scanner.table(test.d222tasks.rows(c))
            path = scanner.orbit(table, x, p)
            self.assertEqual(path[0], path[-1])
            self.assertEqual(len(set(path[:-1])), p)
            if c == 40338:
                self.assertEqual(path, [1, 2, 5, 6, 1])
                self.assertEqual(scanner.tick(table, x // 2), 0)
            else:
                self.assertNotEqual(p & (p-1), 0)

    def test_b2_public_root_steps(self):
        # Inspect the two alternatives of the tag-1 clause of the frozen B2 rule.
        # C 0 x in the separate base case may still hold the partner at zero.
        report = gate.load(test.HERE / "results.json")
        slot = next(s for s in report["slots"] if s["id"] == "B2")
        roots = {}
        moving_zero = []
        for case in slot["panel"]:
            if case["status"] != "proved":
                continue
            c = case["code"]
            rows = scanner.table(test.d222tasks.rows(c))
            if scanner.tick(rows, 0) != 0:
                moving_zero.append(c)
            # B2's V projects onto the first five fields, defaults to zero
            # and uses Int.toNat. Some terminal rows have only three fields.
            data = [[max(0, k) for k in (r + [0]*5)[:5]] for r in case["data"]]
            edges = [r for r in data if r[:2] == [1, 0]]
            roots[c] = len(edges)
            for _, _, b, a, j in edges:
                # For these digits j is the successor relation state.
                prefix = [2, j, rows[a][0], 0]
                self.assertIn(prefix + [rows[b][0]], data)
                self.assertNotIn(prefix + [3+b], data)
        self.assertEqual(roots, {9450: 12, 10257: 7, 13377: 7, 14252: 12, 25902: 7, 28350: 6})
        self.assertEqual(moving_zero, [13377, 14252])

    def test_archive(self):
        slots = test.frozen()
        report = gate.load(test.HERE / "results.json", 32 << 20)
        notes = gate.load(test.HERE / "interpretation.json")
        self.assertEqual((report["credit"], report["spent"]), (False, 0))
        self.assertEqual((report["evidenceMiB"], report["evidenceSeconds"]), (13000, 400))
        self.assertEqual(tuple(report["targets"]), test.prior.MAIN)
        self.assertEqual(tuple(report["controls"]), test.prior.panel()[6:])
        for slot, s, note in zip(slots, report["slots"], notes, strict=True):
            self.assertEqual(slot["id"], s["id"])
            self.assertEqual(slot["id"], note["id"])
            self.assertEqual(tuple(c["code"] for c in s["panel"]), test.prior.panel())
            rules, finders = test.phases(slot)
            if not finders:
                self.assertIsNone(s["example"])
                self.assertIsNone(s["baseline"])
            else:
                ex, _ = test.example(gate.load(test.HERE / rules[-1]["file"]))
                self.assertEqual(ex, s["example"])
                self.assertEqual(s["baseline"]["code"], ex["code"])
            qualified = bool(finders and finders[-1]["status"] == "accepted")
            self.assertEqual(s["selfTest"] is not None, qualified)
            seen = test.authored_families(rules)
            for c in s["panel"]:
                if qualified:
                    self.assertEqual(test.d222tasks.family(c["code"]) in seen, c["seen"])
                else:
                    self.assertEqual(c["status"], "untested")
            for c in s["panel"] + [s["baseline"], s["selfTest"]]:
                if c is None:
                    continue
                allowed = {"search": {"resource", "miss", "rejected"},
                           "evidence": {"resource", "rejected", "proved"},
                           "unavailable": {"untested"}}
                self.assertIn(c["status"], allowed[c["stage"]])
                if c["stage"] == "evidence":
                    gate.validate_data(c["data"])
                else:
                    self.assertIsNone(c["data"])
            self.assertFalse(note["excluded"] and s["cycles"])
            for cycle in s["cycles"]:
                xs = cycle["values"]
                code = cycle["code"]
                if cycle["source"] == "author":
                    self.assertEqual(code, s["example"]["code"])
                else:
                    case = s["panel"][test.prior.panel().index(code)]
                    self.assertEqual(case["status"], "proved")
                    self.assertEqual(cycle["source"], "seen" if case["seen"] else "unseen")
                table = scanner.table(test.d222tasks.rows(code))
                self.assertEqual(scanner.orbit(table, xs[0], len(xs)), xs + xs[:1])
                self.assertGreaterEqual(max(xs).bit_length() - min(xs).bit_length(), 2)
        wl = (test.HERE.parents[3] / "wolfram/ProofFeedback.wl").read_text()
        for name in ("frozen.json", "results.json", "interpretation.json", "rule.txt",
                     "feedback.txt", "finder.txt"):
            self.assertIn(sha256((test.HERE / name).read_bytes()).hexdigest(), wl)

    def test_change_detection(self):
        slots = test.frozen()
        for issue in ["reorder", "mutation", "extra", "missing"]:
            edited = deepcopy(slots)
            drafts = edited[0]["drafts"]
            if issue == "reorder":
                edited.reverse()
            if issue == "mutation":
                drafts[0]["sha256"] = "0"*64
            if issue == "extra":
                drafts.append(drafts[-1])
            if issue == "missing":
                drafts.pop()
            with patch.object(gate, "load", return_value=edited), self.assertRaises(ValueError):
                test.frozen()


@unittest.skipUnless(os.getenv("OEL_EXAM_NATIVE") == "1", "requires isolated Lean")
class Replay(unittest.TestCase):
    def test_verified_panel(self):
        report = gate.load(test.HERE / "results.json")
        with gate.library() as bank:
            for slot, s in zip(test.frozen(), report["slots"], strict=True):
                self.assertEqual(slot["id"], s["id"])
                winners = [t for t in s["panel"] if t["status"] == "proved"]
                if not winners:
                    continue
                rules, _ = test.phases(slot)
                obj = gate.load(test.HERE / rules[-1]["file"])
                with gate.admit(bank, test.rule(obj)) as ses:
                    self.assertEqual(ses[1], rules[-1]["digest"])
                    for case in winners:
                        with self.subTest(slot=s["id"], code=case["code"]):
                            claim = dict(code=case["code"], data=case["data"])
                            test.retry(lambda: test.prior._bounded(ses, claim), {})

    def test_qualified_examples(self):
        with gate.library() as bank:
            for slot in test.frozen():
                rules, finders = test.phases(slot)
                if not finders:
                    continue
                with self.subTest(slot=slot["id"]):
                    obj = gate.load(test.HERE / rules[-1]["file"])
                    ex, data = test.example(obj)
                    with gate.admit(bank, test.rule(obj)) as ses:
                        self.assertEqual(ses[1], rules[-1]["digest"])
                        test.retry(lambda: test._instance(ses, ex["code"], data, ex), {})
