"""The D2.12 comparison changes reading order, never the labeled inputs."""
from copy import deepcopy
from itertools import product
from unittest import TestCase
from unittest.mock import patch

import d2
from oel import d29, d29verify, d212, d212bounds, d212verify
from oel.__main__ import read


def literal_rows(data, n, k, task, direction, policy):
    """Split actual binary strings instead of doing arithmetic on prefixes."""
    rows = {}
    for bits in product("01", repeat=k):
        if direction == "high" and k and bits[0] == "0":
            continue
        p = "".join(bits)
        masks = [0, 0, 0]
        for x in range(1, 1 << n):
            w = f"{x:b}"
            if direction == "low":
                w = w[::-1]
            if not w.startswith(p):
                continue
            s = w[k:]
            if not s and policy == "nonempty":
                continue
            e, t = data[x]
            if e in (1, 2):
                i = int("1" + s, 2) if direction == "high" else int(s[::-1] or "0", 2)
                masks[e-1 if task == "route" else (-t) % 3] |= 1 << i
        v = int((p if direction == "high" else p[::-1]) or "0", 2)
        # The arithmetic pass sees values in increasing integer order.
        rows[tuple(masks)] = min((k, v), rows.get(tuple(masks), (k, v)))
    return rows


class Directions(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.path = d2.EXAMPLES / "d212-directions.json"
        cls.report = read(cls.path)
        cls.old = read(d212.PANEL)
        cls.data = d29verify.verify(cls.old)

    def test_saved_cliques_and_controls(self):
        self.assertEqual(d29.encode(self.report), self.path.read_text())
        d212verify.verify(self.report, self.data)
        for ref, case in zip(self.old["cases"], self.report["cases"]):
            self.assertEqual(case["nonempty"]["low"], {k: ref[k] for k in ("route", "clock", "cuts")})
            for policy, direction in product(d212.POLICIES, d212.DIRECTIONS):
                for cut in case[policy][direction]["cuts"]:
                    self.assertEqual(cut["routeProof"], cut["clockProof"])
        summary = d212.summary(self.report)
        self.assertEqual(summary["graphs"], 1196)
        self.assertEqual(summary["cliqueIntervals"], {
            "nonempty": {"low": {"route": [84, 84], "clock": [99, 100]},
                         "high": {"route": [68, 130], "clock": [112, 205]}},
            "full": {"low": {"route": [85, 85], "clock": [100, 100]},
                     "high": {"route": [66, 135], "clock": [114, 225]}}})
        self.assertEqual(summary["fullLowerBounds"]["high"]["route"], 68)
        top = self.report["cases"][-1]
        # The larger control clique is still valid when empty endings are allowed.
        labels = d212verify._labels(self.data, 16, "route")
        self.assertEqual(d212verify._clique(labels, 16, "route", None,
                         top["nonempty"]["high"]["route"], "high", "full"), 68)

    def test_literal_splits_and_matched_search(self):
        for policy, direction, mode in product(d212.POLICIES, d212.DIRECTIONS, d29.MODES):
            for k in range(7 + int(policy == "full")):
                rows = d212.profiles(self.data, 7, k, mode, direction, policy)
                self.assertEqual(rows, literal_rows(self.data, 7, k, mode, direction, policy))
                # A collapsed row may have different representatives if traversed in a
                # different order. Both searches below use the same actual order.
                self.assertEqual(d212bounds.bounds(rows), d29.bounds(rows))

    def test_search_parity_at_branch_limits(self):
        rows = {}
        for k in range(12):
            for masks, p in d212.profiles(self.data, 11, k, "clock", "high", "full").items():
                rows.setdefault(masks, p)
        for cap in (0, 1, 10, 150):
            with patch.object(d29, "BRANCHES", cap):
                self.assertEqual(d212bounds.bounds(rows, [0]), d29.bounds(rows, [0]))
        with self.assertRaises(RuntimeError):
            d212bounds.bounds(rows, [0, 0])

    def test_corruptions(self):
        for field, value in (("prefixes", [[2, 1]]), ("prefixes", [[0, 0], [0, 0]]),
                             ("prefixes", [[True, 1]]), ("upper", 0)):
            changed = deepcopy(self.report)
            changed["cases"][0]["full"]["high"]["route"][field] = value
            with self.assertRaises(ValueError):
                d212verify.verify(changed, self.data)
        with patch.object(d212, "build", return_value=self.report):
            changed = deepcopy(self.report)
            changed["cases"][-1]["full"]["high"]["clock"]["branches"] -= 1
            with self.assertRaises(ValueError):
                d212.verify(changed)

    def test_bad_colors_and_counts(self):
        rows = d212.profiles(self.data, 8, 4, "clock", "high", "full")
        proof, colors = d212bounds.bounds(rows)
        def check(record, parts):
            d212verify.check_coloring(self.data, 8, "clock", 4, record, parts, "high", "full")
        check(proof, colors)
        with self.assertRaises(ValueError):
            check(dict(proof, edges=proof["edges"] + 1), colors)
        with self.assertRaises(ValueError):
            check(dict(proof, upper=1), [(1 << len(rows))-1])
        with self.assertRaises(ValueError):
            check(proof, [colors[0]] * len(colors))
