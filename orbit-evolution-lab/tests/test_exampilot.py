"""No real credentials, approvals, journals or network destinations."""
from contextlib import ExitStack, nullcontext, redirect_stderr, redirect_stdout
from io import StringIO
import json
import os
from pathlib import Path
import secrets
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from oel import examdriver, examiner, examfake, examhttp, exammeter, exampilot as pilot, examsearch


class Pilot(unittest.TestCase):
    def setUp(self):
        env = ExitStack()
        self.addCleanup(env.close)
        self.root = Path(env.enter_context(TemporaryDirectory()))
        self.key = "plant-" + secrets.token_hex(24)
        self.env = {"OPENAI_API_KEY": self.key}
        env.enter_context(patch.object(pilot, "_home", return_value=self.root))
        env.enter_context(patch.object(pilot, "os", SimpleNamespace(
            path=os.path, getuid=os.getuid, environ=self.env)))
        blocked = env.enter_context(patch("socket.socket", side_effect=AssertionError("no network")))
        self.addCleanup(blocked.assert_not_called)
        self.path = pilot._live_path()
        self.frozen = pilot.verify()

    def test_freeze_and_drift(self):
        obj = json.loads(self.frozen)
        self.assertEqual(obj["transport"]["timeoutSeconds"], 900)
        self.assertEqual((obj["limitMicros"], obj["maxCalls"], obj["table"]), (3584000, 48, 0))
        self.assertEqual((obj["model"], obj["inputRate"], obj["outputRate"]), ("gpt-6.2-sol", 2, 10))
        self.assertEqual([r["pair"] for r in obj["arms"]], [1, 1, 2, 2, 3, 3, 4, 4])
        self.assertEqual([r["arm"] for r in obj["arms"]], ["feedback", "retry", "retry", "feedback"]*2)
        sample = json.loads(pilot.FREEZE.with_name("pilot-rehearsal.json").read_bytes())
        self.assertEqual(sample["manifestSHA256"], pilot._digest(self.frozen))
        self.assertEqual((sample["mode"], sample["proofs"], sample["totals"]["calls"]), ("fake", 8, 32))
        for change in (patch.object(pilot, "_revision", return_value="a"*64),
                       patch.object(examiner, "helper", return_value=b"changed"),
                       patch.object(pilot.examprompts, "examples", return_value={}),
                       patch.object(examdriver, "_schedule", return_value=[(1, "retry")]),
                       patch.dict(pilot.cal.BUDGET, model="other"),
                       patch.dict(pilot.cal.BUDGET, inputRate=3),
                       patch.dict(pilot.cal.BUDGET, searchFirstOutput=5000),
                       patch.object(examhttp, "TIMEOUT", 180),
                       patch.object(examhttp, "HOST", "localhost")):
            with change, self.assertRaises(pilot.Refused):
                pilot.verify()

    def test_no_helper_rereads_after_verification(self):
        # A checkout switch after the freeze cannot change a later finder build.
        with patch.object(examiner, "LEAN", self.root):
            for name in pilot._LEAN:
                self.assertTrue(examiner.helper(name))

    def test_default_and_ci_never_touch_credentials_or_state(self):
        with (patch.object(examhttp, "os", SimpleNamespace(environ={"CI": "true"})),
              patch.object(pilot, "_home") as home, patch.object(pilot, "_execute") as run,
              redirect_stdout(StringIO()), redirect_stderr(StringIO())):
            self.assertEqual(pilot.main([]), 0)
            self.assertEqual(pilot.main(["--check"]), 0)
            self.assertEqual(pilot.main(["--run", "--check"]), 1)
            with self.assertRaisesRegex(pilot.Refused, "disabled in CI"):
                pilot._launch()
            self.assertEqual(self.env, {"OPENAI_API_KEY": self.key})
            home.assert_not_called()
            run.assert_not_called()

    def test_private_gate(self):
        # Intentionally use dummy bytes which can never authorize the actual pilot.
        with self.assertRaisesRegex(pilot.Refused, "missing"):
            pilot._approved_path(b"dummy")
        approval = self.root / "approved.json"
        approval.write_bytes(b"dummy")
        approval.chmod(0o644)
        with self.assertRaisesRegex(pilot.Refused, "unsafe"):
            pilot._approved_path(b"dummy")
        approval.chmod(0o600)
        with self.assertRaisesRegex(pilot.Refused, "does not match"):
            pilot._approved_path(self.frozen)
        self.assertEqual(pilot._approved_path(b"dummy"), self.path)
        approval.rename(self.root / "another")
        approval.symlink_to(self.root / "another")
        with self.assertRaisesRegex(pilot.Refused, "unsafe"):
            pilot._approved_path(b"dummy")
        self.root.chmod(0o755)
        with self.assertRaisesRegex(pilot.Refused, "unsafe"):
            pilot._live_path()

    def exercise(self, wire):
        # Use a disposable live-format journal but only the memory-only wire.
        client = examhttp.ResponsesClient(self.key, connection_factory=wire)
        stdout, stderr = StringIO(), StringIO()
        with (patch.object(examiner, "library", return_value=nullcontext(object())),
              redirect_stdout(stdout), redirect_stderr(stderr)):
            report = pilot._execute(self.path, self.frozen, client, live=True)
            rc = pilot.main(["--report"])
        self.assertEqual(rc, int(report["status"] != "completed"))
        self.assertEqual(json.loads(stdout.getvalue()), report)
        ledger = exammeter.inspect(self.path)
        self.assertIsNone(ledger["spent"])
        self.assertEqual(self.path.stat().st_mode & 0o777, 0o600)
        for output in (stdout.getvalue(), stderr.getvalue(), json.dumps(ledger)):
            self.assertNotIn(self.key, output)
        for file in self.root.iterdir():
            self.assertNotIn(self.key.encode(), file.read_bytes())
        with self.assertRaisesRegex(pilot.Refused, "already exists"):
            pilot._approved_path(self.frozen)
        with self.assertRaises(FileExistsError):
            pilot._execute(self.path, self.frozen, client, live=True)
        return ledger, report

    def test_archive_preserved_and_candidate_cannot_run(self):
        self.assertEqual(pilot._digest(pilot.ARCHIVE.read_bytes()), pilot.ARCHIVE_SHA256)
        self.assertEqual(json.loads(self.frozen)["stage"], "offline-warmup")
        with (patch.object(examhttp, "_ci", return_value=False),
              patch.object(pilot, "_approved_path") as paths,
              self.assertRaisesRegex(pilot.Refused, "offline rehearsals only")):
            pilot._launch()
        paths.assert_not_called()
        self.assertEqual(self.env["OPENAI_API_KEY"], self.key)

    def test_archived_summary_needs_the_historical_manifest(self):
        self.path.touch(mode=0o600)
        report = dict(mode="live", manifestSHA256=pilot.ARCHIVE_SHA256)
        with patch.object(pilot.exampilotreport, "build", return_value=report):
            self.assertEqual(pilot._export(), report)
            with (patch.object(pilot, "ARCHIVE", pilot.FREEZE), self.assertRaises(pilot.Refused)):
                pilot._export()

    def test_all_cutoff_wire_stops_before_third_preflight(self):
        wire = examfake.Wire()
        wire.client = examfake.FakeClient("all-cutoff")
        ledger, report = self.exercise(wire)
        self.assertEqual((wire.counts, wire.generations), (2, 2))
        self.assertEqual((report["status"], report["proofs"]), ("halted", 0))
        self.assertEqual(report["rule"]["repairAttempts"], 0)
        self.assertEqual([a["status"] for a in report["attempts"]], ["incomplete"]*2)
        self.assertEqual(ledger["heldMicros"], 0)
        self.assertEqual(report["totals"]["chargedMicros"], ledger["chargedMicros"])
        for call in ledger["calls"]:
            self.assertEqual(call["answer"], "")

    def test_timeout_leaves_full_hold(self):
        wire = examfake.Wire()
        seen = []

        def timeout(**kw):
            seen.append(exammeter.inspect(self.path)["heldMicros"])
            raise TimeoutError(self.key)

        with patch.object(wire.client, "create", timeout):
            ledger, report = self.exercise(wire)
        self.assertEqual(ledger["reason"], "generation timeout")
        self.assertEqual(seen, [144000])
        self.assertEqual((wire.counts, wire.generations), (1, 1))
        self.assertEqual(ledger["calls"][0]["outcome"], "transport-error")
        self.assertEqual((report["status"], report["totals"]["heldMicros"]), ("halted", 144000))

    def test_provider_echo_is_not_persisted(self):
        wire = examfake.Wire()
        with patch.object(wire.client, "create", return_value={"id": self.key}):
            ledger, _ = self.exercise(wire)
        self.assertIsNone(ledger["calls"][0]["receipt"])
        self.assertEqual(ledger["heldMicros"], 144000)

    def test_preflight_failure_blocks_generation(self):
        wire = examfake.Wire()
        with patch.object(wire.client.input_tokens, "count", side_effect=TimeoutError(self.key)):
            ledger, report = self.exercise(wire)
        self.assertEqual((wire.counts, wire.generations), (1, 0))
        self.assertEqual(ledger["reason"], "preflight timeout")
        self.assertEqual((report["status"], ledger["heldMicros"]), ("halted", 0))

    def refused(self, status, fields, *, preflight=False):
        wire = examfake.Wire()
        normal = wire.getresponse
        message = "free-text-canary-" + secrets.token_hex(16)
        raw = json.dumps({"error": dict(fields, message=message)}).encode()

        def response():
            if not preflight and not wire.generations:
                return normal()
            return SimpleNamespace(status=status, length=len(raw), read=lambda n: raw[:n])

        with patch.object(wire, "getresponse", response):
            ledger, report = self.exercise(wire)
        self.assertEqual((wire.counts, wire.generations), (1, 0 if preflight else 1))
        self.assertEqual((ledger["status"], report["status"]), ("halted", "halted"))
        self.assertEqual(ledger["chargedMicros"], 0)
        self.assertNotIn(message.encode(), self.path.read_bytes())
        self.assertNotIn(message, json.dumps(report))
        for field in fields.values():
            self.assertNotIn(field, json.dumps(report))
        return ledger, report

    def test_generation_refusal_preserves_held_amount_and_private_receipt(self):
        fields = dict(type="invalid_request_error", code="unknown_parameter", param="prompt_cache_options")
        ledger, report = self.refused(400, fields)
        self.assertEqual(ledger["reason"], "generation HTTP 400 type=invalid_request_error "
                         "code=unknown_parameter param=prompt_cache_options")
        event, = ledger["calls"]
        self.assertEqual(event["receipt"], dict(httpStatus=400, error=fields))
        self.assertEqual(event["outcome"], "transport-error")
        self.assertFalse(event["answer"])
        self.assertEqual(event["heldMicros"], 144000)
        self.assertEqual(report["totals"]["unknownCalls"], 1)
        self.assertEqual(report["totals"]["heldMicros"], 144000)

    def test_preflight_refusal_records_private_reason_without_dispatch(self):
        ledger, report = self.refused(429, dict(type="tokens", code="rate_limit_exceeded",
                                                param="untrusted field"), preflight=True)
        self.assertEqual(ledger["reason"], "preflight HTTP 429 type=tokens code=rate_limit_exceeded")
        self.assertNotIn(b"untrusted field", self.path.read_bytes())
        self.assertEqual(ledger["calls"], [])
        self.assertEqual(ledger["heldMicros"], 0)
        self.assertEqual(report["totals"]["calls"], 0)
        self.assertEqual(report["availableMicros"], pilot.LIMIT)

    def test_generation_refusal_echoes_neither_key_nor_message(self):
        ledger, _ = self.refused(401, dict(type="auth_error", code=self.key))
        self.assertEqual(ledger["reason"], "generation HTTP 401")
        self.assertEqual(ledger["calls"][0]["receipt"], dict(httpStatus=401, error={}))
        self.assertEqual(ledger["heldMicros"], 144000)

    def test_dated_model_is_recorded_and_stops(self):
        wire = examfake.Wire()
        dated = "gpt-6.2-sol-2099-02-01"
        create = wire.client.create
        with patch.object(wire.client, "create", lambda **kw: dict(create(**kw), model=dated)):
            ledger, report = self.exercise(wire)
        self.assertEqual((wire.counts, wire.generations), (1, 1))
        self.assertEqual(ledger["calls"][0]["receipt"]["model"], dated)
        self.assertEqual(ledger["calls"][0]["outcome"], "unreconciled")
        self.assertEqual((report["status"], report["totals"]["heldMicros"]), ("halted", 144000))

    def test_no_unpriced_cache_activity(self):
        for details in ({"cached_tokens": 0}, {"cached_tokens": 0, "cache_write_tokens": 1},
                        {"cached_tokens": 1, "cache_write_tokens": 0}):
            usage = dict(input_tokens_details=details, input_tokens=20, output_tokens=10,
                         total_tokens=30, output_tokens_details={"reasoning_tokens": 2})
            with self.assertRaisesRegex(exammeter.Halt, "cache"):
                exammeter._usage(dict(model=examhttp.MODEL, service_tier="default", usage=usage),
                                 20, 10)

    def test_complete_schedule_and_wire_privacy(self):
        wire = examfake.Wire()
        with (patch.dict(examfake._SCRIPTS, pilot=("valid", "finder")*8),
              patch.object(examiner, "admit", return_value=nullcontext((None, "a"*64))),
              patch.object(examsearch, "smoke"),
              patch.object(examsearch, "run", return_value=[dict(status="proved", reason="")])):
            ledger, report = self.exercise(wire)
        self.assertEqual((wire.counts, wire.generations, report["proofs"]), (16, 16, 8))
        self.assertEqual(report["status"], "completed")
        for count, request, row in zip(wire.client.counts, wire.client.requests, ledger["calls"]):
            self.assertEqual(count, {k: request[k] for k in ("input", "instructions", "model", "tools")})
            self.assertEqual(request, row["request"])
            self.assertEqual(request["prompt_cache_options"], {"mode": "explicit"})
            for forbidden in (self.key, str(pilot.LAB), "github.com", "numlogic", "27736"):
                self.assertNotIn(forbidden, json.dumps(request))

    @unittest.skipUnless(os.getenv("OEL_EXAM_NATIVE") == "1", "requires isolated Lean")
    def test_native_rehearsal(self):
        self.assertEqual(pilot._encode(pilot.rehearse()),
                         pilot.FREEZE.with_name("pilot-rehearsal.json").read_bytes())
