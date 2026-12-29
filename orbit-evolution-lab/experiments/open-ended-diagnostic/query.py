"""Custodian relay for one normalized template, without publishing the template.

The digest keeps an accidental spoiler out of the board. The vocabulary is
public and small, so this is not a confidentiality guarantee. The remote
custodian compares only against the file behind their prior commitment.
"""
import hashlib
import json
from pathlib import Path
import sys

from custodian import key, statement
from diagnostic import HERE, cpu, digest, dump, lines

PREFIX = "D1/check/"


def query(template):
    return hashlib.sha256((PREFIX + key(template.split())).encode("utf-8")).hexdigest()


def request(run):
    receipt = json.loads((run / "receipt.json").read_bytes())
    if not receipt["valid"] or receipt["summary"] != digest(run / "summary.json"):
        raise ValueError("invalid receipt")
    summary = json.loads((run / "summary.json").read_bytes())
    reason, target = summary["stop"]
    if reason != "await_private_check" or digest(HERE / "manifest.json") != summary["manifest"]:
        raise ValueError("no matching remote request")
    if digest(run / "fit.jsonl.gz") != summary["phases"][0]["sha256"]:
        raise ValueError("changed proposals")
    # The generator id occurs on the raw proposal line first.
    for i, cost, claim in lines(run / "fit.jsonl.gz"):
        if i == target:
            result = query(statement(claim))
            dump(run / "query.json", dict(sha256=result, summary=receipt["summary"], cpu=cpu()))
            return result
    raise ValueError("missing proposal")


if __name__ == "__main__":
    print(request(Path(sys.argv[1])))
