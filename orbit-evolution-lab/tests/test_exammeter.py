"""Fake-only tests of durable reservations and usage reconciliation."""
from pathlib import Path
import sqlite3
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from oel import examcalibration as cal, exammeter as meter
from oel.examfake import FakeClient


def prompt(history):
    return dict(instructions="Propose a rule.", input="λ" + "".join(history))


def submit(m, **changes):
    args = dict(pair=1, arm="feedback", kind="rule", turn=1,
                max_output=24000, render=prompt)
    return m.request(**dict(args, **changes))


class Metering(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.path = Path(temp.name)/"ledger.sqlite"
        sockets = patch("socket.socket", side_effect=AssertionError("network forbidden"))
        self.addCleanup(sockets.stop)
        self.network = sockets.start()
        self.addCleanup(self.network.assert_not_called)

    def test_reserved_before_dispatch_then_charge_once(self):
        client = FakeClient("normal")
        create = client.create
        seen = []

        def dispatch(**request):
            # Read from an independent connection before returning the reply.
            seen.append(meter.inspect(self.path))
            return create(**request)

        with meter.journal(self.path, "normal", 264000) as db:
            with patch.object(client, "create", dispatch):
                m = meter.Meter(db, client)
                row, text = submit(m)
                result = m.finish("completed", "")
        before, = seen
        self.assertEqual((before["heldMicros"], before["availableMicros"]), (264000, 0))
        self.assertEqual(before["calls"][0]["outcome"], "reserved")
        self.assertEqual(before["calls"][0]["request"], client.requests[0])
        self.assertTrue(text)
        self.assertEqual(row["reasoningTokens"], 1300)
        self.assertEqual(row["outputTokens"], 1600)
        charge = 2 * row["countedInput"] + 10 * 1600
        self.assertEqual((result["chargedMicros"], result["heldMicros"],
                          result["availableMicros"], result["spent"]), (charge, 0, 264000-charge, 0))
        self.assertEqual(cal.ceiling(charge), "$0.02")
        self.assertEqual(cal.ceiling(10000), "$0.01")
        self.assertEqual(cal.ceiling(10001), "$0.02")
        call, = meter.inspect(self.path)["calls"]
        self.assertEqual(call["receipt"]["usage"]["total_tokens"], row["countedInput"] + 1600)
        self.assertEqual(call["answer"], text)
        with self.assertRaises(FileExistsError):
            with meter.journal(self.path, "normal", 264000):
                self.fail("journal reopened")

    def test_all_forty_calls_can_exactly_exhaust_the_cap(self):
        client = FakeClient("pilot")

        def count(**req):
            return {"input_tokens": len(req["input"])}

        def full(**req):
            reply = FakeClient("normal").create(**req)
            inp = len(req["input"])
            used = 6000 if inp == 12000 else 4000
            reply["usage"].update(input_tokens=inp, output_tokens=used, total_tokens=inp+used)
            return reply

        with meter.journal(self.path, "pilot", cal.estimate(4)) as db, \
                patch.object(client.input_tokens, "count", count), \
                patch.object(client, "create", side_effect=full) as send:
            m = meter.Meter(db, client)
            for pair in range(1, 5):
                for arm in ("feedback", "retry"):
                    for turn in range(1, 5):
                        submit(m, pair=pair, arm=arm, turn=turn, max_output=30000-6000*turn,
                               render=lambda _: prompt(["r"*11999]))
                    submit(m, pair=pair, arm=arm, kind="finder", max_output=4000,
                           render=lambda _: prompt(["f"*7999]))
            r = m.finish("completed", "")
            self.assertEqual(send.call_count, 40)
            self.assertEqual((r["chargedMicros"], r["heldMicros"], r["availableMicros"]),
                             (3136000, 0, 0))

    def test_insufficient_budget_and_duplicate_slot(self):
        client = FakeClient("normal")
        with meter.journal(self.path, "normal", 263999) as db:
            m = meter.Meter(db, client)
            with self.assertRaises(meter.Halt):
                submit(m)
            self.assertEqual((client.counts, client.requests), ([], []))
            submit(m, max_output=1600)
            with self.assertRaises((meter.Halt, sqlite3.IntegrityError)):
                submit(m, max_output=1600)
            m.finish("completed", "")
            with self.assertRaises(meter.Halt):
                submit(m, turn=2, max_output=1600)
        self.assertEqual(len(client.requests), 1)
        self.assertEqual(len(meter.inspect(self.path)["calls"]), 1)

    def test_reject_stale_balance_and_finder_reuse(self):
        client = FakeClient("normal")
        with meter.journal(self.path, "normal", 3136000) as db:
            m = meter.Meter(db, client)
            with self.assertRaisesRegex(meter.Halt, "earlier rule"):
                submit(m, kind="finder", max_output=4000)
            submit(m)
            with self.assertRaisesRegex(meter.Halt, "shared output"):
                submit(m, turn=2, max_output=22401)
            submit(m, kind="finder", max_output=4000)
            with self.assertRaisesRegex(meter.Halt, "already used"):
                submit(m, kind="finder", max_output=4000)
            with self.assertRaisesRegex(meter.Halt, "already used"):
                submit(m, turn=2, max_output=22400)
            self.assertEqual(len(client.requests), 2)

    def test_unreconciled_responses_block_the_campaign(self):
        faults = (("usage", None), ("model", "other"), ("service_tier", "priority"),
                  ("input_tokens", 1), ("input_tokens", True), ("total_tokens", 0),
                  ("output_tokens", -1), ("output_tokens", 24001),
                  ("output_tokens_details", {"reasoning_tokens": 1601}))
        for index, (key, value) in enumerate(faults):
            with self.subTest(field=key, value=value):
                path = self.path.with_name(f"fault-{index}.db")
                client = FakeClient("normal")
                create = client.create

                def dispatch(**request):
                    reply = create(**request)
                    if key in reply:
                        reply[key] = value
                    else:
                        usage = reply["usage"]
                        usage[key] = value
                        usage["total_tokens"] = (value if key == "total_tokens" else
                                                 usage["input_tokens"] + usage["output_tokens"])
                    return reply

                with meter.journal(path, "normal", 392000) as db:
                    m = meter.Meter(db, client)
                    with patch.object(client, "create", dispatch), self.assertRaises(meter.Halt):
                        submit(m)
                    with self.assertRaises(meter.Halt):
                        submit(m, turn=2, max_output=1600)
                    m.finish("halted", "test")
                report = meter.inspect(path)
                self.assertEqual(len(client.requests), 1)
                self.assertEqual(report["calls"][0]["outcome"], "unreconciled")
                self.assertEqual((report["chargedMicros"], report["heldMicros"],
                                  report["availableMicros"]), (0, 264000, 128000))

    def test_ambiguous_transport_and_interruption(self):
        for fault, expected in ((TimeoutError, meter.Halt), (KeyboardInterrupt, KeyboardInterrupt)):
            path = self.path.with_name(fault.__name__)
            client = FakeClient("normal")
            with patch.object(client, "create", side_effect=fault) as send:
                with self.assertRaises(expected), meter.journal(path, "normal", 392000) as db:
                    submit(meter.Meter(db, client))
                send.assert_called_once()
            report = meter.inspect(path)
            self.assertEqual(report["status"], "halted")
            self.assertEqual(report["heldMicros"], 264000)
            self.assertEqual(report["availableMicros"], 128000)
            self.assertEqual(report["chargedMicros"], 0)

    def test_bad_preflight_does_not_dispatch(self):
        client = FakeClient("normal")
        with meter.journal(self.path, "normal", 392000) as db:
            m = meter.Meter(db, client)
            for count in (None, True, 0, 9.0, -2):
                with patch.object(client.input_tokens, "count", return_value={"input_tokens": count}):
                    with self.assertRaises(meter.Halt):
                        submit(m)
            with patch.object(client.input_tokens, "count", side_effect=TimeoutError):
                with self.assertRaises(meter.Halt):
                    submit(m)
            self.assertEqual(submit(m, render=lambda _: prompt(["x"*36000])), (None, ""))
            self.assertEqual(meter.inspect(self.path)["calls"], [])
            self.assertEqual(client.requests, [])

    def test_preflight_drops_oldest_history_and_matches_request(self):
        client = FakeClient("normal")
        history = ["old"*12000, "recent"]
        with meter.journal(self.path, "normal", 392000) as db:
            m = meter.Meter(db, client)
            row, _ = submit(m, history=history)
            finder, _ = submit(m, kind="finder", max_output=4000, history=history)
            m.finish("completed", "")
        self.assertEqual([x["input"] for x in client.counts],
                         ["λ"+"".join(history), "λrecent", "λ"])
        self.assertEqual((row["history"], finder["history"]), (1, 0))
        self.assertEqual(finder["reservedMicros"], 56000)
        for req, count in zip(client.requests, client.counts[1:], strict=True):
            self.assertEqual({k: req[k] for k in count}, count)
            self.assertEqual(req["tools"], [])
            self.assertFalse(req["store"])
            self.assertFalse(req["stream"])
            self.assertEqual(req["truncation"], "disabled")
            self.assertNotIn("previous_response_id", req)

    def test_cutoff_costs_include_reasoning_and_hide_partial_text(self):
        client = FakeClient("cutoff")
        with meter.journal(self.path, "cutoff", 392000) as db:
            m = meter.Meter(db, client)
            row, text = submit(m, arm="retry", history=["never send"])
            self.assertEqual(client.requests[0]["input"], "λ")
            self.assertEqual((row["outcome"], text), ("incomplete", ""))
            self.assertEqual(row["chargedMicros"], row["inputTokens"]*2 + 240000)
            self.assertEqual(row["heldMicros"], 0)
            self.assertEqual(row["reasoningTokens"], 23700)
            self.assertEqual(meter.inspect(self.path)["calls"][0]["answer"], "")
