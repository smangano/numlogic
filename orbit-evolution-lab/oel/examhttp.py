"""Single-dispatch HTTPS for the metered synthetic pilot.

Only the approved launcher supplies a credential. The meter owns request
reservations, usage checks and stopping decisions. No SDK, session, redirects,
tool calls, retry loop, proxy settings or ambient credentials are used here.
"""
from contextlib import closing
from http.client import HTTPConnection, HTTPSConnection
import json
import os
import re
import ssl
from types import SimpleNamespace


HOST = "api.openai.com"
COUNT_PATH = "/v1/responses/input_tokens"
CREATE_PATH = "/v1/responses"
MODEL = "gpt-6.2-sol"
TIMEOUT = 900  # Per blocking socket operation, not an end-to-end deadline.
MAX_RESPONSE_BYTES = 4 << 20
MAX_ERROR_BYTES = 8192


class TransportError(RuntimeError):
    """Never include the server body, connection exception, headers or key."""


class TransportTimeout(TransportError):
    """A timeout before any HTTP refusal was available."""


class HTTPRefusal(TransportError):
    """Only a status and short ASCII identifiers may reach the private meter."""

    def __init__(self, status, error=None):
        super().__init__("pilot HTTP request refused")
        self.status = status
        self.identifiers = {}
        if isinstance(error, dict):
            for field in ("type", "code", "param"):
                value = error.get(field)
                if type(value) is str and re.fullmatch(r"[A-Za-z][A-Za-z0-9_]{0,63}", value):
                    self.identifiers[field] = value


def _validate(path, data):
    expected = dict(model=MODEL, tools=[])
    if path == CREATE_PATH:
        expected.update(reasoning={"effort": "medium"}, service_tier="default",
                        truncation="disabled", prompt_cache_options={"mode": "explicit"})
        limit = data.get("max_output_tokens")
        if (type(limit) is not int or not 16 <= limit <= 24000 or
                data.get("store") is not False or data.get("stream") is not False):
            raise TransportError("invalid generation options")
        expected.update(max_output_tokens=limit, stream=False, store=False)
    elif path != COUNT_PATH:
        raise TransportError("invalid endpoint")
    for field in ("input", "instructions"):
        if type(data.get(field)) is not str or not data[field]:
            raise TransportError("missing prompt")
        expected[field] = data[field]
    if data != expected:
        raise TransportError("invalid pilot request")


def _unique(items):
    fields = dict(items)
    if len(fields) != len(items):
        raise TransportError("duplicate response field")
    return fields


def _checked_json(data, key):
    # Canonicalize after decoding, so JSON escapes cannot conceal an echoed
    # credential in any key, answer or receipt field. An answer can itself
    # contain JSON, with another layer of escapes decoded by the examiner.
    text = json.dumps(data, ensure_ascii=False, allow_nan=False, separators=(",", ":"))
    if key in text or key in re.sub(
            r"\\\\(?:u00([a-fA-F0-9]{2})|/)",
            lambda m: chr(int(m[1], 16)) if m[1] else "/", text):
        raise TransportError("rejected sensitive data")
    return text.encode("utf-8")


def _read_json(reply, limit, key):
    size = getattr(reply, "length", None)
    if type(size) is int and size > limit:
        raise TransportError("oversized response")
    raw = reply.read(limit + 1)
    if len(raw) > limit or (type(size) is int and len(raw) != size):
        raise TransportError("invalid response size")
    obj = json.loads(raw.decode("utf-8"), object_pairs_hook=_unique)
    if type(obj) is not dict:
        raise TransportError("invalid response")
    _checked_json(obj, key)
    return obj


def _ci():
    return "CI" in os.environ or "GITHUB_ACTIONS" in os.environ


def _connection(host, **opts):
    if _ci():
        raise TransportError("network disabled in CI")
    return HTTPSConnection(host, **opts)


class ResponsesClient:
    """Narrow interface expected by exammeter.Meter. Tests inject a wire double."""

    def __init__(self, key, *, connection_factory=None):
        if type(key) is not str or not re.fullmatch(r"[A-Za-z0-9._~+/-]+=*", key):
            raise TransportError("invalid credential")
        self._key = key
        self._connect = connection_factory or _connection
        self.responses = self
        self.input_tokens = SimpleNamespace(count=self._count)

    def with_options(self, *, max_retries):
        if type(max_retries) is not int or max_retries != 0:
            raise TransportError("automatic retries are forbidden")
        return self

    def _count(self, **request):
        return self._post(COUNT_PATH, request)

    def create(self, **request):
        return self._post(CREATE_PATH, request)

    def _post(self, path, request):
        failure = TransportError("pilot transport failed")
        try:
            _validate(path, request)
            body = _checked_json(request, self._key)
            # A new client context verifies certificates and hostnames. Unlike
            # create_default_context it never enables SSLKEYLOGFILE tracing.
            context = ssl.SSLContext(ssl.PROTOCOL_TLS_CLIENT)
            context.load_default_certs()
            context.set_alpn_protocols(["http/1.1"])
            with closing(self._connect(HOST, timeout=TIMEOUT, context=context)) as conn:
                # A test double must not smuggle a real HTTP client into CI.
                if _ci() and isinstance(conn, HTTPConnection):
                    raise TransportError("network disabled in CI")
                conn.debuglevel = 0
                conn.request("POST", path, body=body,
                             headers={"Content-Type": "application/json", "Accept": "application/json",
                                      "Authorization": "Bearer " + self._key})
                reply = conn.getresponse()
                status = reply.status
                if status == 200:
                    return _read_json(reply, MAX_RESPONSE_BYTES, self._key)
                if type(status) is int and 100 <= status <= 599:
                    # Preserve the status even if reading or validating the
                    # optional error body fails. Never follow a redirect.
                    failure = HTTPRefusal(status)
                    if status >= 400:
                        data = _read_json(reply, MAX_ERROR_BYTES, self._key)
                        failure = HTTPRefusal(status, data.get("error"))
        except TimeoutError:
            if not isinstance(failure, HTTPRefusal):
                failure = TransportTimeout("pilot socket timeout")
        except Exception:
            # A socket, TLS or decoding exception can contain credential data.
            # Exit the handler before raising to discard the exception context.
            pass
        raise failure
