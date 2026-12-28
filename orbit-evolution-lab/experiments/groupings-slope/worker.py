"""One Neo job. Read the supplied bundle before entering an empty filesystem."""

import bisect
import collections
import ctypes
import dataclasses
import fractions
import hashlib
import itertools
import json
import os
import random
import struct
import sys
import time
import types
import zlib

policy, mode = sys.argv[1:]
with open("source.json", "rb") as f:
    modules = json.load(f)
lib = ctypes.CDLL("./fast.so")
# Force lazy symbol resolution before entering the filesystem-free worker.
lib.score, lib.split, lib.forward
# Run via unshare --user --map-root-user --net. This root exists only
# inside the unprivileged namespace. No data files are mounted under it.
os.chroot("empty")
os.chdir("/")
if os.listdir("/"):
    raise RuntimeError("worker root not empty")
blocked = []


def audit(event, args):
    if event == "open" or event.startswith(("os.", "subprocess.", "socket.", "ctypes.dlopen")):
        blocked.append(event)
        raise PermissionError(event)


sys.addaudithook(audit)
for name, src in modules:
    mod = types.ModuleType(name)
    if name == "oel":
        mod.__path__ = []
    mod.__package__ = "oel" if name.startswith("oel") else ""
    sys.modules[name] = mod
    exec(compile(src, name, "exec"), mod.__dict__)

from slope import solve, encode

if mode == "control":
    result = solve(lib, 21566, policy, attempts=32, control=True)
elif mode == "target":
    result = solve(lib, 1494, policy)
else:
    raise ValueError(mode)
if blocked:
    raise PermissionError("attempted file or network access")
result["source"] = hashlib.sha256(encode(modules)).hexdigest()
# Stable gzip stream on Python 3.10, including no filesystem timestamp.
z = zlib.compressobj(6, zlib.DEFLATED, 31)
sys.stdout.buffer.write(z.compress(encode(result)))
sys.stdout.buffer.write(z.flush())
