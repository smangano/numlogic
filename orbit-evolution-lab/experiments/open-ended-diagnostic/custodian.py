"""Private stop service. No calls from enumeration, testing or scheduling."""
import hashlib
import json
from pathlib import Path


def checksum(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def key(fields):
    scope, guard, op, left, right, binding = fields
    if binding != "any" or scope not in ("S", "T", "P") or op not in ("=", "<", "<="):
        raise ValueError("unexpected forecast syntax")
    if op == "=" and right < left:
        left, right = right, left
    return " ".join((scope, guard, op, left, right, binding))


def statement(claim):
    return key((claim[0], *claim[3:], "any"))


def predictions(path, seal):
    if checksum(path) != seal["sha256"]:
        raise ValueError("prediction digest mismatch")
    data = json.loads(Path(path).read_bytes())
    if not data["date"] or not data["nonce"] or len(data["predictions"]) != seal["count"]:
        raise ValueError("invalid commitment")
    result = set()
    for entry in data["predictions"]:
        if not entry["example"] or not entry["templates"]:
            raise ValueError("prediction needs a worked example and exact templates")
        result.update(key(s.split()) for s in entry["templates"])
    return result


def stop_service(directory, seals):
    directory = Path(directory)
    union = predictions(directory / "codex.json", seals["codex"])
    remote = not (directory / "claude.json").exists()
    if not remote:
        union.update(predictions(directory / "claude.json", seals["claude"]))

    def stop(claim):
        if statement(claim) in union:
            return None
        return "await_private_check" if remote else "independent_review"
    return stop
