"""Isolated worker. Loaded with /usr/bin/python3 -IBS -c, reads stdin only."""

import hashlib
import json
import sys
import types
import zlib

# Load all necessary standard modules before closing access to the filesystem.
import collections
import dataclasses
import fractions
import itertools
import random
import time
import typing

request = json.loads(sys.stdin.buffer.read())
seen = []
violations = []


def audit(event, args):
    if event == "import":
        seen.append(args[0])
    if (event == "open" or event.startswith(("os.", "socket.", "subprocess.", "ctypes."))):
        violations.append(event)
        raise PermissionError(event)


sys.addaudithook(audit)
for name, src in request["modules"]:
    mod = types.ModuleType(name)
    if name == "oel":
        mod.__path__ = []
    mod.__package__ = "oel"
    sys.modules[name] = mod
    exec(compile(src, name, "exec"), mod.__dict__)

from oel.grouping_search import RUNS, digest, encode, run


def send(data):
    packet = zlib.compress(encode(data), level=3)
    sys.stdout.buffer.write(len(packet).to_bytes(8, "big") + packet)
    sys.stdout.buffer.flush()


for arm, seed in RUNS:
    result = run(request["code"], arm, seed, request["attempts"])
    if result["fixed"] != request["fixed"]:
        raise ValueError("wrong fixed observation budget")
    if violations:
        raise PermissionError("worker attempted I/O")
    send(result)
    del result
send(dict(python=sys.version, imports=seen, violations=violations,
          source=digest(request["modules"])))
