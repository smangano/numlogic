"""Check the logged corrections without the learner or SAT solver.

This verifies rejected proposals and any reported invariant. It does not
certify SAT solver cores, elapsed time or the nonexistence of an invariant.
"""
import argparse
from collections import Counter
from functools import lru_cache
import json
from pathlib import Path

from CheckOpenCountdown import TARGETS, check, layout, terminal, Residual
from SmallMachineArithmetic import dec, require, step, zero_tail


def read(rows, accept, w):
    q = 0
    for a in w:
        q = rows[q]["01#".index(a)]
    return q in accept


def minimal_size(dfa):
    """All proposals have a basis reaching every state. Refine by right languages."""
    rows, accept = dfa["rows"], dfa["accept"]
    require(rows and all(len(row) == 3 for row in rows), "Invalid DFA shape")
    require(all(type(v) is int and 0 <= v < len(rows) for row in rows + [accept] for v in row),
            "Invalid DFA state")
    seen = {0}
    while True:
        old = len(seen)
        seen |= {v for u in seen for v in rows[u]}
        if old == len(seen):
            break
    require(len(seen) == len(rows), "Unreachable representative")
    partition = [q in accept for q in range(len(rows))]
    while True:
        classes = {}
        refined = []
        for i, row in enumerate(rows):
            signature = (partition[i], *(partition[q] for q in row))
            refined.append(classes.setdefault(signature, len(classes)))
        if len(classes) == len(set(partition)):
            return len(classes)
        partition = refined


def decode(w):
    if w.count("#") != 1 or set(w) - set("01#"):
        return None
    lo, hi = w.split("#")
    if hi.endswith("0"):
        return None
    return len(lo), int((lo + hi)[::-1] or "0", 2)


class Replay:
    def __init__(self, code):
        self.table = dec(code, 3)
        self.slack, self.periods = TARGETS[code]
        self.residual = Residual(self.table, zero_tail(self.table), self.slack, self.periods)

    @lru_cache(None)
    def tick(self, y):
        return step(self.table, 3, y)

    @lru_cache(None)
    def timely(self, i, y):
        for _ in range(i + self.slack):
            y = self.tick(y)
        z = y
        for d in range(1, max(self.periods) + 1):
            z = self.tick(z)
            if z == y and d in self.periods:
                return True
        return False

    def correction(self, dfa, example):
        """Classify the actual failed obligation, checking both sides directly."""
        rows, accept = dfa["rows"], set(dfa["accept"])
        require(len(example) in (1, 2), "Invalid correction")
        w = example[0]
        src = decode(w)
        yes = read(rows, accept, w)
        if len(example) == 1:
            if src is None:
                require(yes, "Malformed word was rejected")
                return "syntax"
            i, y = src
            if not yes:
                require(i == y.bit_length(), "Rejected word was not initial")
                return "initial"
            require(i == 0 and not self.timely(0, y), "Incorrect terminal correction")
            return "return"

        # These two tests precede the advance check. Recheck them by
        # different finite products before counting a closure failure.
        layout(rows, accept)
        terminal(self.residual, rows, accept)
        require(src is not None and src[0] > 0 and yes, "Bad premise")
        i, y = src
        v = example[1]
        require(decode(v) == (i - 1, self.tick(y)), "Not the actual successor")
        require(not read(rows, accept, v), "Successor was accepted")
        if i == y.bit_length():
            return "advance from initial"
        if not self.timely(i, y):
            return "advance from forced negative"
        return "advance with both labels open"


def replay(events):
    start = events[0]
    code = start["code"]
    test = Replay(code)
    require(start["event"] == "start" and start["goal"] == [test.slack, list(test.periods)],
            "Unexpected goal")
    expected = {"build"}
    prefixes, suffixes = {""}, {""}
    kinds = Counter()
    sizes = []
    dfa = None
    for event in events[1:]:
        kind = event["event"]
        if kind == "timeout":
            require(event is events[-1] and "finished" not in expected, "Invalid timeout")
            require(event["elapsed"] >= event["budget"] > 0, "Early timeout")
            break
        require(kind in expected, f"Unexpected event {kind}, expected {expected}")
        if kind == "build":
            require((event["prefixes"], event["suffixes"]) == (len(prefixes), len(suffixes)),
                    "Table size mismatch")
            expected = {"solve", "miss"}
        elif kind == "solve":
            expected = {"core", "candidate"}
        elif kind == "core":
            extra = event["add"]
            require(extra and all(w and w[-1] in "01#" and w not in prefixes and w[:-1] in prefixes
                                  for w in extra), "Invalid prefix expansion")
            prefixes.update(extra)
            expected = {"build"}
        elif kind == "candidate":
            dfa = event["dfa"]
            sizes.append((len(dfa["rows"]), minimal_size(dfa)))
            expected = {"correct", "valid", "miss"}
        elif kind == "correct":
            example = event["example"]
            kinds[test.correction(dfa, example)] += 1
            new = {w[i:] for w in example for i in range(len(w)+1)} - suffixes
            require(new, "No new suffixes after a correction")
            suffixes.update(new)
            expected = {"build"}
        elif kind == "valid":
            require(event["dfa"] == dfa, "Different reader certified")
            check(code, dfa)
            expected = {"finished"}
        elif kind == "miss":
            x = event["seed"]
            require(not test.timely(x.bit_length(), x), "Listed period deadline met")
            print("Listed return failed. Inspect actual orbit separately.", code, x)
            expected = {"finished"}
        else:
            require(kind == "finished" and event is events[-1], "Invalid completion")
    require(events[-1]["event"] in ("timeout", "finished"), "Incomplete log")
    print(code, events[-1]["event"], "candidates", len(sizes),
          "cores", sum(e["event"] == "core" for e in events))
    print("Corrections", dict(kinds))
    if sizes:
        print("Peak raw and minimized states", *map(max, zip(*sizes)), "last", sizes[-1])
    stages = Counter()
    for begin, end in zip(events, events[1:]):
        delta = end.get("t", end.get("elapsed")) - begin["t"]
        require(delta >= 0, "Nonmonotone timestamps")
        stages[begin["event"]] += delta
    print("Seconds from solve to next event including censored calls", round(stages["solve"], 2))
    if events[-1]["budget"] == 1200:
        times = [e["t"] for e in events if e["event"] == "candidate"]
        print("Candidates by minutes 1, 5, 10, 15, 20",
              [sum(t <= m * 60 for t in times) for m in (1, 5, 10, 15, 20)])
    print("Last worker event", events[-2]["event"], events[-2]["t"])
    return kinds, sizes


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("logs", type=Path, nargs="+")
    for path in parser.parse_args().logs:
        replay([json.loads(line) for line in path.read_text().splitlines()])
