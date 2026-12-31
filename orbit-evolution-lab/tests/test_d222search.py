"""Check the frozen D2.22a baseline independently of Z3 and the Lean replay."""

from collections import Counter
from itertools import combinations_with_replacement, islice
import json
import unittest

from oel import d222, d222search as search, d222tasks as tasks


ALPHABET = ["zero", "one"] + [
    f"{event}:{reg}={value}" for reg in ("last", "index", "parity", "state")
    for value in range(3 if reg == "state" else 2) for event in ("zero", "one", "end")]


def tick(code, x):
    q = raw = 0
    for i in range(x.bit_length() + 2):
        row = 2*q + (x >> i & 1)
        q, out = divmod(code // 6**row % 6, 2)
        raw |= out << i
    return raw >> 1


def counts(rows, x):
    """Tabulate actual occurrences, including the empty word's terminal events."""
    events = Counter()
    word = bin(x)[2:][::-1] if x else ""
    q = 0
    for i in range(len(word)+1):
        event = "end" if i == len(word) else ("zero", "one")[int(word[i])]
        prefix = word[:i]
        events[event] += 1
        events[f"{event}:last={prefix[-1:] or '0'}"] += 1
        events[f"{event}:index={i%2}"] += 1
        events[f"{event}:parity={prefix.count('1')%2}"] += 1
        events[f"{event}:state={q}"] += 1
        if event != "end":
            q = rows[2*q + int(word[i])][0]
    return [len(word)] + [events[k] for k in ALPHABET]


def price(args, x):
    total = state = 0
    while x:
        x, bit = divmod(x, 2)
        edge = 2*state + bit
        total += args["pay"][edge]
        state = args["next"][edge]
    return total + args["end"][state]


class Enumeration(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = json.loads((tasks.HERE / "report.json").read_text())
        cls.tasks = tasks.check()["tasks"]
        cls.results = cls.report["results"]
        cls.deltas = {}
        for task in cls.tasks:
            code, rows = task["code"], task["rows"]
            inputs = range(256)
            outputs = inputs
            for gap in (1, 2):
                outputs = [tick(code, x) for x in outputs]
                values = {x: counts(rows, x) for x in set(inputs).union(outputs)}
                cls.deltas[code, gap] = [tuple(b-a for a, b in zip(values[x], values[y]))
                                         for x, y in enumerate(outputs)]

    def test_public_inventory(self):
        codes = [t["code"] for t in self.tasks]
        self.assertEqual([r["code"] for r in self.results], codes)
        self.assertEqual((len(codes), len(set(codes))), (30, 30))
        self.assertEqual(len({t["family"] for t in self.tasks}), 13)
        self.assertEqual(sum(len(t["sites"]) for t in self.tasks), 54)
        self.assertEqual(Counter(t["kind"] for t in self.tasks),
                         {"bound": 5, "certificate": 4, "whole goal": 21})
        for t in self.tasks:
            self.assertEqual(t["code"], sum((2*q+b)*6**i for i, (q, b) in enumerate(t["rows"])))

    def test_no_earlier_sample_survivors(self):
        self.assertEqual(self.report["budgets"], [2048, 20480])
        self.assertEqual(self.report["alphabet"], ALPHABET)
        order = list(islice(((ids, g) for size in range(5)
                             for ids in combinations_with_replacement(range(29), size)
                             for g in (1, 2)), 20480))
        self.assertEqual(list(islice(search.proposals(), 20480)), order)
        for r in self.results:
            code = r["code"]
            deltas = {g: sorted(set(self.deltas[code, g]), reverse=True) for g in (1, 2)}
            for rank, (ids, g) in enumerate(order, 1):
                if all(d[0] + sum(d[i+1] for i in ids) <= 0 for d in deltas[g]):
                    self.assertEqual((r["rank"], r["terms"], r["price"]["gap"]),
                                     (rank, [ALPHABET[i] for i in ids], g), code)
                    break
            else:
                self.assertEqual((r["rank"], r["terms"], r["price"]), (0, [], None), code)
            checked = int(bool(r["rank"]))
            self.assertEqual((r["tried"], r["checked"], r["screened"]), (rank, checked, rank-checked))

    def test_compiled_prices(self):
        for t, r in zip(self.tasks, self.results):
            if r["price"] is None:
                continue
            args = search.compile_price(t["rows"], r["terms"], r["price"]["gap"])
            self.assertEqual(args, r["price"])
            for x in [*range(256), 2**257+3, 2**511-1]:
                scores = counts(t["rows"], x)
                self.assertEqual(scores, search.features(t["rows"], x))
                extra = sum(scores[1+ALPHABET.index(k)] for k in r["terms"])
                self.assertEqual(price(args, x), scores[0]+extra)

    def test_every_unit_count(self):
        rows = tasks.rows(315)
        readers = [search.compile_price(rows, [name], 1) for name in ALPHABET]
        for x in range(256):
            width, *terms = counts(rows, x)
            self.assertEqual([price(reader, x)-width for reader in readers], terms)

    def test_integer_exclusions(self):
        self.assertEqual(sum(len(r["exclusions"]) for r in self.results), 30)
        for t, r in zip(self.tasks, self.results):
            gaps = [c["gap"] for c in r["exclusions"]]
            self.assertEqual(gaps, sorted(set(gaps)))
            for cert in r["exclusions"]:
                g, terms = cert["gap"], cert["weights"]
                self.assertEqual(r["rank"], 0)
                self.assertEqual(cert, search.certificate(t["rows"], g, terms))
                delta = self.deltas[t["code"], g]
                gains = [sum(w*delta[x][j] for x, w in terms) for j in range(30)]
                self.assertEqual(gains, [cert["widthGain"], *cert["termGains"]])
                self.assertGreater(gains[0], 0)
                self.assertGreaterEqual(min(gains[1:]), 0)

    def test_degenerate_and_invalid_obstructions(self):
        self.assertEqual(search.separating_sum([(1, -2), (0, 1)]), [[0, 1], [1, 2]])
        self.assertEqual(search.separating_sum([(1, -1), (-1, 1)]), [])
        # 315 sends 1 to 2. The width increases but some terminal events disappear.
        for weights in ([], [[0, 1]], [[1, 1]], [[1, 0]], [[1, -1]], [[1, True]], [[256, 1]]):
            with self.assertRaises(ValueError):
                search.certificate(tasks.rows(315), 1, weights)

    def test_block_control(self):
        self.assertEqual(self.report["matcher"], d222.direct_block())
        self.assertEqual(self.report["matcher"], [
            dict(x=2, y=5, gap=1, before=0, after=2),
            dict(x=1, y=5, gap=2, before=0, after=2)])
