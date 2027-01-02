"""Trace the original public A4 finder. No changes to its graph operations."""
from hashlib import sha256
import json

from . import examfeedback as old
from . import examsearch as search

BASE = old.HERE / 'A4-finder-1.txt'
HERE = old.HERE.parent / "a4"
TARGETS = (13820, 40554)
CONTROLS = (37550, 321)
REASONS = {-1: "arc limit", -2: "bound failure", -3: "emission failure",
           -4: "expansion stopped", -5: "round limit", 1: "emitted"}


def source():
    src = BASE.read_bytes()
    if sha256(src).hexdigest() != '6fb4458f7ff94eb20bf74d7caf9368b78165207ffdc5576e6a34dc9ff2e35e72':
        raise ValueError("unexpected starting finder")
    prefix, rest = src.decode().split('def paAttempt ')
    main = rest[rest.index('def search '):].split('  for cfg in configs do')[0]
    return search.program((prefix + (HERE/'trace.txt').read_text() + '\n' + main +
        '  return some (configs.map fun cfg => explain a orbit cfg.1 cfg.2)\n').encode())


def traces():
    out = []
    with search.engine() as engine:
        for code in TARGETS:
            for reason, depth, sensitive, *path in search.find(engine, source(), code)["data"]:
                out.append(dict(code=code, depth=depth, sensitive=bool(sensitive),
                                path=list(map(list, zip(path[::2], path[1::2], strict=True))),
                                reason=REASONS[reason]))
    return out


if __name__ == "__main__":
    print(json.dumps(traces(), indent=2))
