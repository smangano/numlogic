"""Integration, abuse and regression controls for the public data interface."""

from copy import deepcopy
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from oel import counter
from oel.driver import check, produce
from oel.scanner import table, tick
from oel.record import invoke, record
from run_controls import ROOT, claim, scan, trials


def rename(rows):
    swap = (0, 2, 1)
    return [[swap[q], bit] for i in swap for q, bit in rows[2*i:2*i+2]]


def zero_run(code=321, floor=1, period=2):
    return claim(code, "counter", mark=[1, 0], floor=floor, delay=1, period=period)


def transfer(source, target):
    return {"format": "oel.claim.v1", "method": "projection", "rows": source, "args": {"target": target}}


class ScannerTests(unittest.TestCase):
    def test_m10_adapter_and_renamed_states(self):
        for code in {2574, *(c for _, c, *_ in trials())}:
            data = scan.transitions(code)
            rows, swapped = table(data), table(rename(data))
            for x in [*range(256), 1 << 1024, (1 << 1025) - 65]:
                expected = scan.step(code, x)
                self.assertEqual(tick(rows, x), expected)
                self.assertEqual(tick(swapped, x), expected)
        self.assertEqual(tick(table(scan.transitions(29127)), 0), 1)
        self.assertEqual(tick(table(scan.transitions(7998)), 1), 0)
        self.assertEqual(tick(table(scan.transitions(7998)), 17), 8)

    def test_invalid_or_nonsilent(self):
        data = scan.transitions(321)
        for row in ([False, 0], [1, True], [3, 1], [1, -1], [1], "10"):
            with self.assertRaises(ValueError):
                table([row] + data[1:])
        with self.assertRaisesRegex(ValueError, "nonsilent"):
            table([[0, 0]] * 4 + [[2, 1], [2, 1]])  # even unreachable tails


class RunTests(unittest.TestCase):
    def test_induction_is_generic_and_replay_is_separate(self):
        for candidate in (zero_run(), zero_run(25902, 0, 1)):
            for data in (candidate["rows"], rename(candidate["rows"])):
                candidate = dict(candidate, rows=data)
                packet = produce(candidate)
                self.assertEqual(len(packet["body"]["invariant"]), 4)
                with patch.object(counter, "_infer", side_effect=AssertionError):
                    self.assertEqual(check(candidate, packet)["verdict"], "verified")
                args = candidate["args"]
                for x in [*range(256), 1 << 2048]:
                    z = counter.score(args, x)
                    if z > args["floor"]:
                        self.assertLess(counter.score(args, tick(table(data), x)), z)

    def test_run_damage(self):
        candidate = zero_run()
        packet = produce(candidate)
        for entry in ([0, 0, 0, 0], [0, 0, 1, 1], [0, 0, -1, 0], [0, 1, 1, 0], [0, 0, True, 0]):
            damaged = deepcopy(packet)
            damaged["body"]["invariant"][0] = entry
            self.assertEqual(check(candidate, damaged)["verdict"], "invalid")
        for key in ("invariant", "terminal"):
            damaged = deepcopy(packet)
            del damaged["body"][key]
            self.assertEqual(check(candidate, damaged)["verdict"], "invalid")

    def test_flush_and_inconclusive_inference(self):
        # Every bit emits zero. The empty image has run length zero, but
        # the prefix invariant counts untrimmed zeros and cannot prove it.
        candidate = zero_run(0, 0, 1)
        packet = produce(candidate)
        self.assertEqual(check(candidate, packet)["verdict"], "unsupported")
        self.assertIn("bound", packet["body"])
        # With a second zero transition emitting 1, the retained flush
        # really can contain a marked bit. No credit for trailing padding.
        rows = table([[1, 0], [0, 0], [2, 1], [0, 0], [2, 0], [0, 0]])
        with self.assertRaisesRegex(ValueError, "flush"):
            counter._verify(rows, [0, 1], 0,
                            [[0, 1, 0, 0], [1, 0, 0, 0], [2, 0, 0, 0]])


class DriverTests(unittest.TestCase):
    def test_witness_recomputed_and_bound(self):
        for _, _, candidate, expected, seed in trials():
            if expected != "refuted":
                continue
            for packet in (produce(candidate, [seed]), produce(candidate)):
                result = check(candidate, packet)
                self.assertEqual(result["verdict"], "refuted")
                path = list(map(int, result["trace"]))
                self.assertEqual(path[1:], [tick(table(candidate["rows"]), x) for x in path[:-1]])
        good = zero_run()
        self.assertEqual(check(good, dict(produce(good), kind="witness", body=86))["verdict"], "invalid")

    def test_damage_wrong_machine_missing_proof_and_bad_formats(self):
        good = zero_run()
        packet = produce(good)
        for evidence in (None, {}, [], dict(packet, body={}), dict(packet, format="other"),
                         dict(packet, candidate=zero_run(25902, 0, 1)),
                         dict(packet, candidate=zero_run(321, True, 2)),
                         dict(packet, kind="witness", body=True), dict(packet, axiom="sorry")):
            self.assertEqual(check(good, evidence)["verdict"], "invalid")
        for change in ({"floor": 65}, {"period": 0}, {"mark": [True, 0]}, {"delay": -1}, {"x": 1}):
            bad = dict(good, args=dict(good["args"], **change))
            self.assertEqual(check(bad, produce(bad))["verdict"], "invalid")
        unfamiliar = dict(good, method="unrecognized", args={"program": "do not execute"})
        result = produce(unfamiliar)
        self.assertEqual(result["candidate"], unfamiliar)
        self.assertEqual(check(unfamiliar, result)["verdict"], "unsupported")

    def test_projection_requires_real_target_and_no_cycles(self):
        src, dst = scan.transitions(13173), scan.transitions(17262)
        proj = transfer(src, dst)
        packet = produce(proj)
        target = produce(claim(17262, "binary", rank=[[0, 1], [0, 0]], delay=0, period=2))
        self.assertEqual(check(proj, packet)["verdict"], "conditional")
        self.assertEqual(check(proj, packet, [target])["verdict"], "verified")
        damaged = deepcopy(target)
        damaged["body"]["edges"] = []
        for deps in ([damaged], [produce(zero_run())], [target, target], [None], [packet]):
            self.assertEqual(check(proj, packet, deps)["verdict"], "invalid")
        a = scan.transitions(7998)
        b = a[:-1] + [[0, 0]]  # same halving map with a different unreachable row
        first, back = transfer(a, b), transfer(b, a)
        self.assertEqual(check(first, produce(first), [produce(back)])["verdict"], "invalid")
        self.assertEqual(check(transfer(a, a), produce(transfer(a, a)))["verdict"], "invalid")
        false = transfer(src, a)
        self.assertEqual(check(false, produce(false))["verdict"], "refuted")

    def test_record_supplied_proof_and_unsupported_claim(self):
        good = zero_run()
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            assisted = record(root / "replay", good, supplied=produce(good))
            self.assertEqual(assisted["evidence"], "assisted")
            self.assertEqual(assisted["result"]["verdict"], "verified")
            self.assertEqual(assisted["production_ms"], 0)
            other = dict(good, method="experimental")
            attempt = record(root / "archive", other)
            self.assertEqual(attempt["result"]["verdict"], "unsupported")
            self.assertEqual(json.loads((root / "archive/claim.json").read_text()), other)
            with self.assertRaises(FileExistsError):
                record(root / "archive", good)

    def test_cli_snapshot_and_data_binding(self):
        example = ROOT / "examples" / "321-counter.claim.json"
        packet, _ = invoke("produce", example)
        saved = example.with_name("321-counter.evidence.json")
        self.assertEqual(packet, json.loads(saved.read_text()))
        replay, _ = invoke("check", example, saved)
        self.assertEqual(replay["verdict"], "verified")
        snapshot = json.loads((example.parent / "review.json").read_text())
        self.assertEqual(snapshot["format"], "oel.review.v1")
        self.assertEqual([(case["id"], case["verdict"]) for case in snapshot["cases"]],
                         [(name, verdict) for name, _, _, verdict, _ in trials()])
        for field, value in replay.items():
            self.assertEqual(snapshot["cases"][0][field], value)

    def test_cli_rejects_duplicate_keys_and_noninteger_numbers(self):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "candidate.json"
            for text in ('{"args":0,"args":1}', '{"x":0.1}', 'NaN', '[] []'):
                path.write_text(text)
                command = [sys.executable, "-B", "-m", "oel", "produce", str(path)]
                failed = subprocess.run(command, capture_output=True, cwd=ROOT)
                self.assertEqual(failed.returncode, 2)
                self.assertFalse(failed.stdout)
