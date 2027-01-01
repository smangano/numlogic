"""Exercise the HTTP boundary without a socket, provider or real credential."""
import contextlib
from io import StringIO
import json
import secrets
import ssl
import traceback
from types import SimpleNamespace
import unittest
from unittest.mock import Mock, patch

from oel import examhttp as wire


def body():
    return dict(model="gpt-6.2-sol", tools=[], input="∀ n, f n ≤ n", instructions="Propose a proof.")


def generation():
    return dict(**body(), store=False, stream=False, max_output_tokens=12000,
                truncation="disabled", reasoning={"effort": "medium"}, service_tier="default",
                prompt_cache_options={"mode": "explicit"})


class Transport(unittest.TestCase):
    def setUp(self):
        self.key = "canary-" + secrets.token_hex(16)
        net = patch("socket.socket", side_effect=AssertionError("network forbidden"))
        self.addCleanup(net.stop)
        self.addCleanup(net.start().assert_not_called)
        self.factory = Mock()
        self.conn = self.factory.return_value
        self.reply = self.conn.getresponse.return_value
        self.reply.status = 200
        self.client = wire.ResponsesClient(self.key, connection_factory=self.factory)
        self.api = self.client.with_options(max_retries=0).responses

    def test_fixed_origin_and_exact_wire_data(self):
        count = {"input_tokens": 18}
        reply = {"model": "gpt-6.2-sol-2099-02-01", "usage": {"output_tokens": 57}}
        for action, path, data, receipt in (
                (self.api.input_tokens.count, "/v1/responses/input_tokens", body(), count),
                (self.api.create, "/v1/responses", generation(), reply)):
            self.factory.reset_mock()
            self.reply.read.return_value = json.dumps(receipt).encode()
            self.assertEqual(action(**data), receipt)
            self.factory.assert_called_once()
            args, opts = self.factory.call_args
            self.assertEqual(args, ("api.openai.com",))
            self.assertEqual(opts["timeout"], 900)
            context = opts["context"]
            self.assertEqual(context.verify_mode, ssl.CERT_REQUIRED)
            self.assertTrue(context.check_hostname)
            self.assertIsNone(context.keylog_filename)
            self.assertEqual(self.conn.debuglevel, 0)
            self.conn.request.assert_called_once()
            args, kwargs = self.conn.request.call_args
            self.assertEqual(args, ("POST", path))
            self.assertEqual(json.loads(kwargs["body"]), data)
            self.assertNotIn(self.key.encode(), kwargs["body"])
            self.assertEqual(kwargs["headers"], {"Accept": "application/json",
                                                 "Content-Type": "application/json",
                                                 "Authorization": "Bearer " + self.key})
            self.reply.read.assert_called_once_with(wire.MAX_RESPONSE_BYTES + 1)
            self.conn.close.assert_called_once()

    def test_ci_never_opens_the_real_connection(self):
        for flag in ("CI", "GITHUB_ACTIONS"):
            with patch.object(wire, "os", SimpleNamespace(environ={flag: "true"})), \
                    patch.object(wire, "HTTPSConnection") as connect:
                client = wire.ResponsesClient(self.key)
                with self.assertRaises(wire.TransportError):
                    client.responses.input_tokens.count(**body())
                with self.assertRaises(wire.TransportError):
                    client.responses.create(**generation())
                connect.assert_not_called()
                real_shape = Mock(spec=wire.HTTPConnection)
                client = wire.ResponsesClient(self.key, connection_factory=Mock(return_value=real_shape))
                with self.assertRaises(wire.TransportError):
                    client.responses.create(**generation())
                real_shape.request.assert_not_called()

    def test_no_automatic_retries_or_modified_options(self):
        for key in (None, "", "a\r\nb", "Bearer example"):
            with self.assertRaises(wire.TransportError):
                wire.ResponsesClient(key, connection_factory=self.factory)
        for retries in (False, 1, 2):
            with self.assertRaises(wire.TransportError):
                self.client.with_options(max_retries=retries)
        for update in (dict(model="other"), dict(tools=[{"type": "web_search"}]), dict(input=[]),
                       dict(instructions=""), dict(metadata={}), dict(input=self.key)):
            for send, original in ((self.api.input_tokens.count, body()), (self.api.create, generation())):
                with self.assertRaises(wire.TransportError):
                    send(**dict(original, **update))
        for update in (dict(store=0), dict(store=True), dict(stream=True), dict(truncation="auto"),
                       dict(max_output_tokens=True), dict(max_output_tokens=24001),
                       dict(max_output_tokens=0), dict(service_tier="priority"),
                       dict(reasoning={"effort": "low"}), dict(prompt_cache_options={"mode": "auto"}),
                       dict(prompt_cache_options={"mode": "explicit", "breakpoints": [1]})):
            with self.assertRaises(wire.TransportError):
                self.api.create(**dict(generation(), **update))
        with self.assertRaises(wire.TransportError):
            self.api.input_tokens.count(**generation())
        self.factory.assert_not_called()

    def test_failure_does_not_retry_redirect_or_echo(self):
        log = StringIO()
        escaped = r"\u0063" + self.key[1:]
        with contextlib.redirect_stdout(log), contextlib.redirect_stderr(log):
            for status, raw in (
                    (307, b""), (401, self.key.encode()), (429, b""), (500, b""),
                    (200, TimeoutError(self.key)), (200, b"x" * (wire.MAX_RESPONSE_BYTES + 1)),
                    (200, b""), (200, b"[]"), (200, b'{"x":NaN}'), (200, b"\xff"),
                    (200, b'{"model":1,"model":2}'), (200, b'{"id":"\\ud800"}'),
                    (200, json.dumps(dict(output=[{"text": self.key}])).encode()),
                    (200, ('{"usage":{"note":"' + escaped + '"}}').encode()),
                    (200, json.dumps(dict(output=[{"text": '{"check":"' + escaped + '"}'}])).encode())):
                self.factory.reset_mock()
                self.reply.status = status
                self.reply.read.side_effect = [raw]
                with self.assertRaises(wire.TransportError) as failure:
                    self.api.create(**generation())
                self.factory.assert_called_once()
                self.conn.request.assert_called_once()
                self.conn.close.assert_called_once()
                if status != 200:
                    self.assertIsInstance(failure.exception, wire.HTTPRefusal)
                    self.assertEqual(failure.exception.status, status)
                    self.assertEqual(failure.exception.identifiers, {})
                    if status >= 400:
                        self.reply.read.assert_called_once_with(wire.MAX_ERROR_BYTES + 1)
                    else:
                        self.reply.read.assert_not_called()
                self.assertIsNone(failure.exception.__context__)
                traceback.print_exception(failure.exception, file=log)
        self.assertNotIn(self.key, log.getvalue())
        self.assertNotIn(escaped, log.getvalue())

    def test_only_short_identifiers_survive_a_refusal(self):
        self.reply.status = 429
        self.reply.reason = "private response reason"
        for invalid in ("", "x"*65, "some words", "line\n", "sk-example", "../private",
                        "user@example.org", "café", 123, True, None, ["nested"], {"key": "value"}):
            with self.subTest(value=invalid):
                self.factory.reset_mock()
                fields = dict(type="rate_limit_error", code="limit_2", param=invalid,
                              message="private_message", request_id="private_id")
                self.reply.read.return_value = json.dumps({"error": fields}).encode()
                with self.assertRaises(wire.HTTPRefusal) as caught:
                    self.api.input_tokens.count(**body())
                failure = caught.exception
                self.assertEqual(failure.status, 429)
                self.assertEqual(failure.identifiers, {"type": "rate_limit_error", "code": "limit_2"})
                self.assertNotIn("private", str(failure))
                self.assertIsNone(failure.__context__)
                self.conn.request.assert_called_once()
                self.conn.close.assert_called_once()

    def test_status_survives_unreadable_or_sensitive_error(self):
        self.reply.status = 400
        # Use a key that is itself a valid identifier. Check escaped echoes too.
        key = "test" + secrets.token_hex(16)
        client = wire.ResponsesClient(key, connection_factory=self.factory)
        escaped = r"\u0074" + key[1:]
        oversized = wire.MAX_ERROR_BYTES + 1
        for length, raw in (
                (None, b'{"error":{"code":"a","code":"b"}}'),
                (None, b'{"error":{"code":"a"},"error":{"type":"b"}}'),
                (None, b'{"error":"invalid"}'), (None, b"<html>private</html>"),
                (None, b"\xff"), (None, TimeoutError(key)), (None, b" " * oversized),
                (2, b'{"error":{"code":"a"}}'), (oversized, b""),
                (None, ('{"error":{"type":"' + escaped + '"}}').encode()),
                (None, json.dumps({"error": {"param": key, "code": "a"}}).encode())):
            self.factory.reset_mock()
            self.reply.length = length
            self.reply.read.side_effect = [raw]
            with self.assertRaises(wire.HTTPRefusal) as caught:
                client.create(**generation())
            self.assertEqual(caught.exception.status, 400)
            self.assertEqual(caught.exception.identifiers, {})
            self.assertNotIn(key, str(caught.exception))
            self.assertIsNone(caught.exception.__context__)
            self.conn.request.assert_called_once()
            self.conn.close.assert_called_once()
            if length == oversized:
                self.reply.read.assert_not_called()
            else:
                self.reply.read.assert_called_once_with(oversized)

    def test_short_reply_and_connection_timeout(self):
        self.reply.length = 150
        self.reply.read.return_value = b'{"input_tokens":18}'
        with self.assertRaises(wire.TransportError):
            self.api.input_tokens.count(**body())
        self.factory.reset_mock()
        self.factory.side_effect = TimeoutError(self.key)
        with self.assertRaises(wire.TransportTimeout) as failure:
            self.api.create(**generation())
        self.assertNotIn(self.key, str(failure.exception))
        self.assertIsNone(failure.exception.__context__)
        self.factory.assert_called_once()
