"""Translate existing public certificates to the offline examiner's integer rows.

No proposal or cached proof is imported into the kernel. The synthetic example
exercises both earlier indices of a two-step price maximum.
"""
from hashlib import sha256
import json

from . import d27lean, d222ccolumns, d222tasks, scanner


def _archive(name, digest):
    raw = (d222tasks.D2 / name).read_bytes()
    if sha256(raw).hexdigest() != digest:
        raise ValueError(f"public calibration archive changed: {name}")
    return json.loads(raw)


def _credit(wires, a, t, zero, pos):
    if len(zero) > 1 or len(pos) > 1:
        raise ValueError("expected at most one cap per suffix class")
    return [a, t, len(zero), *(zero or [0]), len(pos), *(pos or [0]), *wires]


def _prices():
    baseline = _archive("d222/report.json",
                        "256bad6e55f55b92194bd2286ddbce045bdc000fdf986c1c9dc471f1cd0ed729")
    review = _archive("d222/review.json",
                      "3a6f1895983cfcc2bef7265df48c6e51891ccf4b59e2548136d592c107d164b7")
    splits = _archive("d222b/report.json",
                      "3bf679a7f50f0b4b50351671c8d059d77c89a8729be3993f53b375e4a50ba62d")
    # One known certificate per table. The ordered controls are a subset of
    # the scanner fits, and the post-review panel adds five further tables.
    args = {r["code"]: r["direct"] for r in baseline["results"] if r["direct"]}
    for case in review:
        args[case["code"]] = case["memory"]
    for case in splits["cases"]:
        for run in case["runs"]:
            if run["method"] == "guided" and run["price"]:
                args[case["code"]] = run["price"]
    public = {t["code"]: t["rows"] for t in d222tasks.check()["tasks"]}
    if len(args) != 20:
        raise ValueError("expected twenty public pricing controls")
    for code, price in sorted(args.items()):
        credits = d27lean._credits(scanner.table(public[code]), price)
        data = [[price["gap"]], price["next"], price["pay"], price["end"]]
        yield dict(code=code, data=data+[_credit(*node) for node in credits])


def _layers(table, depth):
    """Cover starting columns, close the final level and share equal subtries.

    Level zero consists of the empty trie and the leaf. At each later level
    zero still denotes empty. Each nonempty node packs three lower-level IDs.
    The first row holds root IDs and chunk counts, one integer per level. A
    chunk has at most 32 entries to keep kernel lookup costs small. Each
    inclusion is checked by Lean, independent of the method of construction.
    """
    layers = [{} for _ in range(depth+1)]

    def encode(words):
        if not words:
            return 0
        if not words[0]:
            return 1
        packed = 0
        for q in range(3):
            child = encode([w[1:] for w in words if w[0] == q])
            if child >= 1024:
                raise ValueError("block calibration trie needs wider IDs")
            packed += child << (10*q)
        layer = layers[len(words[0])]
        return layer.setdefault(packed, len(layer)+1)

    roots, frontier = [], {()}
    for i in range(1, depth+1):
        frontier = {d222ccolumns.advance(table, qs, b, True)
                    for qs in frontier for b in (0, 1)}
        if i == depth:
            todo = list(frontier)
            for qs in todo:
                for b in (0, 1):
                    child = d222ccolumns.advance(table, qs, b, False)
                    if child not in frontier:
                        frontier.add(child)
                        todo.append(child)
        roots.append(encode(list(frontier)))
    data = [[]]
    for root, layer in zip(roots, layers[1:], strict=True):
        if len(layer) >= 1024:
            raise ValueError("block calibration trie needs wider IDs")
        nodes = [0, *layer]
        chunks = [nodes[j:j+32] for j in range(0, len(nodes), 32)]
        data[0].append(root + 1024*len(chunks))
        data.extend(chunks)
    return data


def _block():
    report = _archive("d222c/report.json",
                      "54f774d91776417197d8063c5c02525ad5ef34bdad78d3c9d0aac31ef0cbda82")
    item, = (row for row in report["cases"] if row["code"] == 14247)
    witness = item["runs"][0]
    if (witness["status"] != "closed" or witness["depth"] != 14 or
            witness["solution"] != [[i, 0] for i in range(14)]):
        raise ValueError("expected fourteen consecutive width guards")
    return dict(code=item["code"], data=_layers(scanner.table(item["rows"]), 14))


def _combined():
    # F(x) = 1 - (x % 2). The saved price gives the following trajectories.
    # 0 -> 1 -> 0 costs 4,3,4 and requires the initial price.
    # 3 -> 0 -> 1 costs 2,4,3 and requires the price after one step.
    data = [[2], [0, 1, 2, 2, 2, 2], [5, 1, 1, 1, 1, 1], [4, 2, 0]]
    data.extend(_credit([1, 1], a, 0, [3], []) for a in range(3))
    data.append(_credit([2], 0, 0, [], [2]))
    data.extend(_credit([1], a, 1, [1], []) for a in (0, 1))
    data.extend(_credit([1], a, 2, [-1], []) for a in range(3))
    return dict(code=27736, data=data, synthetic=True)


def cases(rule):
    """Read the requested public calibration only after generic rule acceptance."""
    if rule == "price":
        return list(_prices())
    if rule == "block":
        return [_block()]
    if rule == "combined":
        return [_combined()]
    raise ValueError("unknown calibration rule")
