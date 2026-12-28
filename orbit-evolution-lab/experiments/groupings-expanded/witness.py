"""Post-lock audit of the chosen forward witness, without a search for alternatives.

All inputs to this script are produced by this development run. For each
affordable control it verifies a path in the quotient graph using one concrete
integer edge witness per step. The integers need not lie on the same orbit.
"""

from collections import Counter
from hashlib import sha256
import json
from pathlib import Path

from check import Audit, CONTROLS, identity, product, require, unpack
from oel.grouping_product import scanner
from oel.scanner import tick

HERE = Path(__file__).resolve().parent


def path(joint, witnesses, word):
    # Work backwards from the unconstrained final vertex.
    suffixes = dict.fromkeys(range(len(joint.moves)), ())
    for m in reversed(word):
        prefixes = {}
        for i, j, x in witnesses:
            if j in suffixes and joint.moves[i] == m and i not in prefixes:
                prefixes[i] = ((i, j, x),) + suffixes[j]
        suffixes = prefixes
    return next(iter(suffixes.values()), None)


def audit(root):
    runner = Audit(root/"locked")
    report = json.loads((root/"verified/comparison.json").read_bytes())
    positive = [entry for entry in report["comparisons"] if entry["forward"].get("archive_clear")]
    require(len(positive) == 1, "unexpected set of surviving comparisons")
    case, = positive
    word = case["forward"]["word"]
    rows = scanner(runner.code)
    count = Counter()
    seen = set()
    digest = sha256()
    for name in CONTROLS:
        for row in runner.read(name)["log"]:
            if row[3] != "admitted" or row[5] > case["band"]:
                continue
            joint = unpack(row[6])
            token = sha256(identity(joint)).digest()
            if token in seen:
                continue
            seen.add(token)
            edges = path(joint, product(runner.code, joint).witnesses, word)
            require(edges is not None and len(edges) == len(word), "control excludes witness")
            for k, (i,j,x) in enumerate(edges):
                y = tick(rows, x)
                require((joint.vertex(x), joint.vertex(y)) == (i,j), "wrong concrete edge")
                require(y.bit_length() - x.bit_length() == word[k], "wrong move")
                require(not k or i == edges[k-1][1], "disconnected graph path")
            count[name] += 1
            digest.update(token)
            digest.update(json.dumps(edges, separators=(",", ":")).encode())
    require(len(seen) == case["forward"]["controls_checked"], "archive count changed")
    # Verify the comparison against the same direct winners at every cap.
    direct = {}
    for arm in ("uniform", "directed"):
        row = runner.read(arm+"-0")
        direct[arm] = {}
        for band, entry in row["winners"].items():
            joint = unpack(row["log"][entry["at"]-1][6])
            route = path(joint, product(runner.code, joint).witnesses, word)
            direct[arm][band] = dict(states=joint.states, admits=route is not None)
    return dict(key=case["key"], word=word, distinct=len(seen),
                concrete_edges_checked=len(seen)*len(word),
                first_occurrence=count, paths_sha256=digest.hexdigest(), direct=direct)


if __name__ == "__main__":
    print(json.dumps(audit(HERE), sort_keys=True, indent=2))
