"""Scripted Responses client for offline driver rehearsals.

Only the call ordinal selects an answer. Input counts use a deterministic
UTF-8 length proxy. Illustrative output totals already include reasoning.
No credentials, SDK, model, network, or target tables are needed.
"""
from copy import deepcopy
import json
from pathlib import Path
from types import SimpleNamespace


_EXAMPLES = Path(__file__).resolve().parents[1] / "examples/d2/examiner"
_SCRIPTS = {
    "normal": ("valid", "finder"),
    "bad-json": ("malformed", "valid", "finder"),
    "cutoff": ("cutoff",),
    "all-cutoff": ("cutoff",) * 8,
    "missing-usage": ("missing",),
    "cap": (),
    "pilot": ("invalid-proof", "valid", "invalid-finder", "finder") * 8,
}


def _inputs(request):
    size = sum(len(request[key].encode("utf-8")) for key in ("instructions", "input"))
    return (size + 2) // 3 + 12


class FakeClient:
    """A finite script with separate preflight and generation logs."""

    def __init__(self, scenario):
        if scenario not in _SCRIPTS:
            raise ValueError("unknown fake scenario")
        self.scenario = scenario
        self.requests = []
        self.counts = []
        self.responses = self
        self.input_tokens = SimpleNamespace(count=self._count)

    def with_options(self, *, max_retries):
        if type(max_retries) is not int or max_retries != 0:
            raise ValueError("automatic retries must be disabled")
        return self

    def _count(self, **request):
        self.counts.append(deepcopy(request))
        return {"object": "response.input_tokens", "input_tokens": _inputs(request)}

    def create(self, **request):
        index = len(self.requests)
        self.requests.append(deepcopy(request))
        script = _SCRIPTS[self.scenario]
        if index >= len(script):
            raise AssertionError("unexpected extra fake generation")
        step = script[index]
        if step == "malformed":
            text, used, reasoning = '{"check":', 80, 60
        elif step == "invalid-proof":
            sample = json.loads((_EXAMPLES / "repair.json").read_text(encoding="utf-8"))
            text = json.dumps(sample["turns"][0]["rule"], ensure_ascii=False)
            used, reasoning = 500, 400
        elif step == "invalid-finder":
            text = "def search (_ : List (List Nat)) : Option (List (List Int)) := some missingData"
            used, reasoning = 120, 40
        elif step == "finder":
            text = (_EXAMPLES / "EraseSearch.lean").read_text(encoding="utf-8")
            used, reasoning = 120, 40
        else:
            # Even incomplete or unmetered replies contain a valid-looking
            # proposal. A driver that ignores the envelope would accept it.
            text = (_EXAMPLES / "erase.json").read_text(encoding="utf-8")
            used = request["max_output_tokens"] if step == "cutoff" else 1600
            reasoning = max(0, used - 300)

        status = "incomplete" if step == "cutoff" else "completed"
        ident = f"fake-{self.scenario}-{index+1}"
        message = dict(id="msg-"+ident, type="message", role="assistant", status=status,
                       content=[dict(type="output_text", text=text, annotations=[])])
        reply = dict(id="resp-"+ident, object="response", model=request["model"],
                     service_tier="default", status=status, error=None, output=[message],
                     incomplete_details=dict(reason="max_output_tokens") if step == "cutoff" else None)
        if step != "missing":
            inputs = _inputs(request)
            reply["usage"] = dict(input_tokens=inputs, output_tokens=used, total_tokens=inputs+used,
                                  input_tokens_details=dict(cached_tokens=0, cache_write_tokens=0),
                                  output_tokens_details=dict(reasoning_tokens=reasoning))
        return reply


class Wire:
    """A memory-only HTTP boundary. No socket, key, or headers are retained."""

    def __init__(self):
        self.client = FakeClient("pilot")
        self.counts = self.generations = 0

    def __call__(self, host, **options):
        from . import examhttp
        if host != examhttp.HOST or options.get("timeout") != examhttp.TIMEOUT:
            raise ValueError("unexpected rehearsal endpoint")
        return self

    def request(self, method, path, *, body, headers):
        from . import examhttp
        if method != "POST" or not headers["Authorization"].startswith("Bearer "):
            raise ValueError("unexpected rehearsal request")
        payload = json.loads(body)
        if path == examhttp.COUNT_PATH:
            self.counts += 1
            result = self.client.input_tokens.count(**payload)
        elif path == examhttp.CREATE_PATH:
            self.generations += 1
            result = self.client.create(**payload)
        else:
            raise ValueError("unexpected rehearsal route")
        self.content = json.dumps(result).encode()

    def getresponse(self):
        return SimpleNamespace(status=200, length=len(self.content),
                               read=lambda n: self.content[:n])

    def close(self):
        self.content = b""
