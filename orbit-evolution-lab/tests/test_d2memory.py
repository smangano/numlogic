"""Persistent mathematical memory and the separation of proofs from provenance."""
import json
from pathlib import Path
import sqlite3
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import d2
from oel import d2audit, d2journal, d2lean, d2memory, d2memory_cli
from oel.__main__ import read


def simple(n=2):
    return {"defs": [{"name": "times", "params": [["u", "int"]],
                      "body": ["mul", ["int", n], ["var", "u"]]}],
            "body": ["int", 0]}


META = dict(title="Trial", origin="generator")
SNAPSHOT = d2.EXAMPLES / "memory.json"


class JournalTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.path = Path(tmp.name) / "a b#.sqlite"
        d2journal.initialize(self.path)

    def test_restart_distinct_occurrences_single_artifact(self):
        with d2memory.Memory(self.path) as m:
            first = m.save(simple(), **META)
            checkpoint = m.snapshot()
            with self.assertRaises(sqlite3.IntegrityError):
                m.db.execute("DELETE FROM events")
        with self.assertRaises(FileExistsError):
            d2journal.initialize(self.path)
        with d2memory.Memory(self.path) as m:
            second = m.save(simple(), parents=[1], **META)
            self.assertEqual(m.snapshot(1), checkpoint)
            self.assertEqual(first["artifact"], second["artifact"])
            self.assertNotEqual(first["id"], second["id"])
            self.assertEqual(m.db.execute("SELECT count(*) FROM objects").fetchone()[0], 1)
            self.assertEqual(m.snapshot(0)["head"], d2journal.EMPTY)
            with self.assertRaisesRegex(ValueError, "history head"):
                d2audit.verify(m.snapshot(1), head=second["id"])
            with self.assertRaises(ValueError):
                m.snapshot(3)
            d2audit.verify(m.snapshot(), head=second["id"])

    def test_atomic_capacity_and_invalid_program(self):
        with d2memory.Memory(self.path) as m:
            for program in (None, [], {"defs": [], "body": ["var", "oops"]}):
                with self.assertRaises(ValueError):
                    m.save(program, **META)
            for n in (True, 0, -1, 1, 2**100):
                with self.assertRaises(ValueError):
                    m.save(simple(), parents=[n], **META)
            self.assertEqual(m.snapshot()["events"], [])
            m.save(simple(), **META)
            budget = m._head()[2]
        small = self.path.with_suffix(".small")
        d2journal.initialize(small, budget+10)
        with d2memory.Memory(small) as m:
            m.save(simple(), **META)
            before = m.snapshot()
            with self.assertRaisesRegex(ValueError, "budget"):
                m.save(simple(3), **META)
            self.assertEqual(m.snapshot(), before)
            self.assertEqual(m.db.execute("SELECT count(*) FROM objects").fetchone()[0], 1)

    def test_use_records_alias_not_just_similar_code(self):
        draft = {"defs": [], "body": ["call", "twice", ["int", 8]]}
        with d2memory.Memory(self.path) as m:
            m.save(simple(), **META)
            bad = m.save(draft, use=(1, "times", "wrong"), **META)
            self.assertEqual((bad["status"], bad["requested"], bad["uses"]), ("rejected", [1], []))
            good = m.save(draft, use=(1, "times", "twice"), parents=[2], **META)
            self.assertEqual(good["draft"], draft)
            self.assertEqual(good["uses"], [1])
            duplicate = m.save(good["program"], **META)
            self.assertEqual(duplicate["uses"], [])
            snap = m.snapshot()
            d2audit.verify(snap)
            entry, = d2memory_cli.library(snap["events"])
            self.assertEqual(len(entry["occurrences"]), 3)
            self.assertEqual(entry["imports"], [dict(source=1, seq=3, alias="twice", status="saved")])

    def test_review_protect_release_and_capacity(self):
        review = dict(origin="reviewer", partner="another program", reason="zero wins")
        with d2memory.Memory(self.path) as m:
            for i in range(13):
                m.save(simple(i), **META)
            for i in range(12):
                m.review("protect", i+1, "times", **review)
            checkpoint = m.snapshot()
            for n in (1, 13):
                with self.assertRaises(ValueError):
                    m.review("protect", n, "times", **review)
            with self.assertRaisesRegex(ValueError, "only Sal"):
                m.review("release", 1, "times", **review)
            m.review("release", 1, "times", origin="Sal", reason="test only")
            m.review("protect", 13, "times", **review)
            old = d2audit.verify(checkpoint)["protected"]
            new = d2audit.verify(m.snapshot())["protected"]
            self.assertEqual(len(new), 12)
            self.assertEqual(old[1:], new[:-1])
            self.assertEqual(m.snapshot(25), checkpoint)
            self.assertEqual(m.get(1)["program"], simple(0))

    def test_open_rejected_and_checker_failure_are_never_premises(self):
        with d2memory.Memory(self.path) as m:
            claim = {"law": {"defs": [], "body": ["bool", True]}}
            e = m.attempt(claim, **META)
            self.assertEqual((e["status"], e["failed"]), ("open", "expression"))
            e = m.attempt(claim, evidence={"verdict": "proved"}, **META)
            self.assertEqual(e["status"], "rejected")
            with patch.object(d2lean, "replay", side_effect=RuntimeError("unavailable")):
                e = m.attempt(read(d2.EXAMPLES / "law.json"), **META)
            self.assertEqual((e["status"], e["failed"]), ("error", "checker"))
            m.note("A possible stronger invariant", parents=[1], **META)
            for n in range(1, 5):
                e = m.compose(n, 1, **META)
                self.assertEqual((e["status"], e["premises"]), ("rejected", []))
            self.assertEqual(d2audit.verify(m.snapshot(), replay=True)["replayed"], [])

    def test_process_boundary_and_exit_codes(self):
        def cli(*args, code=0):
            p = subprocess.run([sys.executable, "-B", "-S", d2.__file__, "memory", *args],
                               text=True, capture_output=True, cwd=self.path.parent)
            self.assertEqual(p.returncode, code, p.stderr)
            return json.loads(p.stdout)
        meta = ["--origin", "test", "--title", "A guess"]
        cli("note", self.path, "Consider the middle term", *meta)
        e = cli("attempt", self.path, d2.EXAMPLES / "law.json", "--evidence",
                d2.EXAMPLES / "evidence.json", "--parent", "1", *meta, code=1)
        self.assertEqual(e["status"], "rejected")
        self.assertEqual(cli("list", self.path, "--status", "rejected"), [e])
        self.assertEqual(cli("show", self.path, "2", "--field", "claim"), read(d2.EXAMPLES / "law.json"))
        snap = cli("export", self.path, "--at", "1")
        self.assertEqual(d2audit.verify(snap)["events"], 1)

    def test_cli_response_and_receipt_are_independently_replayable(self):
        def cli(*args):
            p = subprocess.run([sys.executable, "-B", "-S", d2.__file__, "memory", *args],
                               text=True, capture_output=True, cwd=self.path.parent)
            self.assertEqual(p.returncode, 0, p.stderr)
            return json.loads(p.stdout)
        with d2memory.Memory(self.path) as m:
            self.assertEqual(m.attempt(read(SNAPSHOT)["events"][3]["claim"],
                                       **META)["status"], "refuted")
        response = cli("respond", self.path, "1", "--origin", "test", "--title", "Try again")
        self.assertEqual((response["status"], response["premises"]), ("proved", []))
        self.assertEqual(response["response"]["seq"], 1)
        self.assertTrue(response["response"]["passed"])
        plain = cli("export", self.path)
        self.assertNotIn("replay", plain)
        path = self.path.parent / "plain.json"
        path.write_text(json.dumps(plain))
        checked = cli("verify", path, "--replay", "--receipt", "--head", plain["head"])
        self.assertEqual(plain["head"], checked["replay"]["head"])
        self.assertEqual([e["status"] for e in checked["replay"]["events"]], ["refuted", "proved"])
        self.assertEqual(d2audit.verify(checked)["replayed"], [])

    def test_restore_partial_budget_failure_and_independent_continuation(self):
        with d2memory.Memory(self.path) as m:
            m.save(simple(), **META)
            prefix = m.snapshot()
            m.note("A private hint", **META)
        fork = self.path.with_suffix(".fork")
        with self.assertRaisesRegex(ValueError, "budget"):
            d2audit.restore(prefix, fork, budget=1)
        self.assertFalse(fork.exists())
        d2audit.restore(prefix, fork, head=prefix["head"])
        with self.assertRaises(FileExistsError):
            d2audit.restore(prefix, fork)
        with d2memory.Memory(fork) as m:
            self.assertEqual(m.snapshot(), prefix)
            draft = {"defs": [], "body": ["call", "twice", ["int", 8]]}
            child = m.save(draft, use=(1, "times", "twice"), **META)
            self.assertEqual(child["seq"], 2)
        with d2memory.Memory(self.path) as m:
            self.assertEqual(m.get(2)["kind"], "note")


class SnapshotTests(unittest.TestCase):
    def test_regressions_and_fresh_kernel_replay(self):
        snapshot = read(SNAPSHOT)
        events = snapshot["events"]
        self.assertEqual([e["status"] for e in events],
                         ["saved", "protected", "open", "refuted", "proved", "proved", "proved",
                          "saved", "proved", "refuted", "refuted", "refuted", "rejected", "refuted"])
        self.assertEqual(events[3]["witness"], {"word": [False]})
        self.assertEqual(events[4]["uses"], [4])
        self.assertEqual(events[5]["parents"], [4])
        self.assertEqual(events[5]["uses"], [3])
        self.assertEqual(events[5]["response"], {"seq": 4, "kind": "word",
                         "word": [False], "from": "eq", "to": "le", "left": 0,
                         "right": 1, "passed": True})
        self.assertEqual(events[6]["premises"], [5, 6])
        self.assertTrue(events[13]["response"]["passed"])
        self.assertEqual(events[13]["witness"], {"word": []})
        for e, (_, _, rows) in zip(events[8:12], d2.fixtures()):
            self.assertEqual(e["claim"]["rows"], rows)
            self.assertEqual(e["program"], events[8]["program"])
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "restored"
            self.assertEqual(d2audit.restore(snapshot, path)["replayed"],
                             [4, 5, 6, 7, 9, 10, 11, 12, 14])
            with d2memory.Memory(path) as m:
                self.assertEqual(m.snapshot(), {k: v for k, v in snapshot.items() if k != "replay"})
                self.assertEqual(snapshot["replay"]["head"], snapshot["head"])

    def test_checksum_links_and_forged_source(self):
        snapshot = read(SNAPSHOT)
        snapshot["events"][1]["reason"] = "rewritten"
        with self.assertRaisesRegex(ValueError, "checksum"):
            d2audit.verify(snapshot)
        for change in ({"premises": [3, 6]}, {"requested": [5, 8]},
                       {"parents": [True]}, {"source": "untrusted"}, {"origin": ""}):
            # Even if the sender recomputes every digest, structural checks must run.
            snapshot = read(SNAPSHOT)
            del snapshot["replay"]
            del snapshot["events"][7:]
            e = snapshot["events"][-1]
            e.update(change)
            e["artifact"] = d2journal.digest({k: e[k] for k in d2journal.CONTENT})
            e["id"] = snapshot["head"] = d2journal.digest(
                {k: v for k, v in e.items() if k not in d2journal.CONTENT and k != "id"})
            with self.assertRaises(ValueError):
                d2audit.verify(snapshot)

    def test_response_recomputed_even_if_link_is_rehashed(self):
        for change in ({"seq": 3}, {"seq": 6}, {"passed": False}, {"left": False},
                       {"right": 2}, {"to": "lt"}, {"word": [True]}):
            snapshot = read(SNAPSHOT)
            del snapshot["replay"]
            del snapshot["events"][6:]
            e = snapshot["events"][-1]
            e["response"].update(change)
            e["id"] = snapshot["head"] = d2journal.digest(
                {k: v for k, v in e.items() if k not in d2journal.CONTENT and k != "id"})
            with self.subTest(change=change), self.assertRaises(ValueError):
                d2audit.verify(snapshot)
