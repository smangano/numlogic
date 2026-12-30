"""D2.7 provenance, compiler, equivalence and certificate regressions."""
from copy import deepcopy
from decimal import Decimal
from itertools import product
import json
import unittest
from unittest.mock import patch

import d2
from oel import d27, d27lean, d27program as lang, d27search as search, priced, scanner
from oel.__main__ import read


class Discovery(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = read(d2.EXAMPLES / "d27-discovery.json")
        cls.old = read(d2.HERE / "examples/m14/315.json")
        cls.readers = {r["method"]: r["winner"]["args"] for r in cls.report["runs"]}
        cls.readers["M14"] = cls.old["candidate"]["args"]

    def test_inferred_period_and_parameters(self):
        self.assertEqual(lang.clock(self.report["rows"]), dict(periods={"1": 1, "2": 63}, missing=0, gap=2))
        self.assertEqual(lang.clock([[0, 0]]*6)["gap"], 1)
        with patch.object(search, "search", side_effect=AssertionError), \
                patch.object(priced, "produce", side_effect=AssertionError):
            check = d27.verify(self.report, self.old)
        self.assertFalse(check["repeated"])
        self.assertEqual(check["replayed"], 0)
        self.assertEqual([r["attempts"] for r in self.report["runs"]], [4478, 10112, 122370])
        for r in self.report["runs"]:
            winner = r["winner"]
            self.assertEqual({t["op"] for t in winner["program"]["terms"]}, {"end", "count"})
            self.assertLessEqual(r["attempts"], search.BUDGET)
            self.assertEqual(r["submitted"], 1+r["stats"]["unsupported"])
            self.assertEqual(r["stats"]["no_fit"] + r["stats"]["screened"] + r["submitted"],
                             r["attempts"])

    def test_program_compiler_including_both_flags(self):
        # The published winners use no flags. Exercise both on other data.
        p = dict(next=[1, 0, 0, 1], width=2, terms=[
            dict(op="count", index=0, coefficient=2),
            dict(op="end", index=1, coefficient=1),
            dict(op="ever", index=2, coefficient=8),
            dict(op="parity", index=1, coefficient=4)])
        a = lang.compile_measure(p, 2)
        for x in [*range(512), 2**255+7]:
            self.assertEqual(lang.measure(p, x), d27.price(a, x))
        for bad in (dict(p, width=0), dict(p, width=True), dict(p, next=[0, 0, 0, 0]),
                    dict(p, terms=p["terms"]*2), dict(p, terms=[dict(op="end", index=2, coefficient=1)])):
            with self.assertRaises(ValueError):
                lang.compile_measure(bad, 2)
        with self.assertRaises(ValueError):
            d27.price(a, -1)

    def test_global_comparison_and_renaming(self):
        a, b, c, ref = self.readers.values()
        self.assertEqual(d27.compare(a, b), dict(equal=True, pairs=7))
        self.assertEqual(c, ref)
        self.assertEqual(d27.compare(a, ref), dict(equal=False, seed=1, left=4, right=2))
        self.assertEqual(d27.price(ref, scanner.tick(d27.ROWS, 68)), 10)
        self.assertEqual(d27.price(a, 68), 14)
        for reader in (a, b):
            self.assertEqual(reader["next"][:2], reader["next"][-2:])
            self.assertEqual(reader["pay"][:2], reader["pay"][-2:])
            self.assertEqual(reader["end"][0], reader["end"][-1])
            # The original M14 referee must retain its five-state limit.
            with self.assertRaises(ValueError):
                priced.validate(reader)

    def test_pair_offsets_and_empty_word(self):
        a = dict(next=[0, 0], pay=[1, 1], end=[0], gap=1)
        b = dict(a, pay=[2, 1])
        # The low bit zero cannot be the last bit in a positive canonical word.
        self.assertEqual(d27.compare(a, b)["seed"], 2)
        self.assertEqual(d27.compare(a, dict(a, end=[1]))["seed"], 0)
        for charges in product((1, 2), repeat=4):
            c = dict(next=[1, 0, 1, 1], pay=list(charges), end=[0, 1], gap=1)
            result = d27.compare(a, c)
            self.assertEqual(result["equal"], all(d27.price(a, x) == d27.price(c, x)
                                                 for x in range(64)))
            if not result["equal"]:
                self.assertNotEqual(d27.price(a, result["seed"]), d27.price(c, result["seed"]))

    def test_two_archived_prices_after_search(self):
        # These are the two FOUND records in 0e23dfb, not inputs to discover().
        log = d2.HERE.parent / "claude/automata/results/neo/wdfa-315.txt"
        rows = [json.loads(s.removeprefix("FOUND "), parse_float=Decimal)
                for s in log.read_text().splitlines() if s.startswith("FOUND ")]
        archived = []
        for r in rows:
            if (r["code"], r["n"], r["g"]) != (315, 5, 2):
                continue
            self.assertTrue(all(x == int(x) for x in r["sol"]))
            values = list(map(int, r["sol"]))
            archived.append(dict(gap=2, next=r["dfa"], pay=values[:10], end=values[10:]))
        self.assertEqual(len(archived), 2)
        self.assertEqual(self.readers["ordered"], archived[0])
        a = self.readers["guided"]
        collapsed = dict(next=[q if q != 5 else 0 for q in a["next"][:-2]],
                         pay=a["pay"][:-2], end=a["end"][:-1], gap=a["gap"])
        self.assertEqual(collapsed, archived[1])
        self.assertTrue(d27.compare(self.readers["random"], archived[1])["equal"])

    def test_compiled_proofs_are_the_exported_files(self):
        for method in search.POLICIES:
            source = d27lean.render(self.readers[method])
            self.assertEqual(source, (d2.EXAMPLES / f"D27{method.title()}.lean").read_text())
            self.assertNotIn("SmallMachine315Price", source)
            self.assertIn("theorem cycles : Cycles 315", source)
        self.assertEqual(d27lean.agreement(self.readers),
                         (d2.EXAMPLES / "D27Agreement.lean").read_text())
        with self.assertRaises(ValueError):
            d27lean.render(dict(self.readers["ordered"], gap=1))

    def test_reject_broken_proofs_and_ledger(self):
        for field in ("program", "args", "body"):
            w = deepcopy(self.report["runs"][0]["winner"])
            if field == "body":
                w["body"]["nodes"].pop()
            elif field == "program":
                w["program"]["width"] += 1
            else:
                w["args"]["next"][0] = True
            with self.assertRaises(ValueError):
                d27._check_winner(d27.ROWS, 2, w)
        with self.assertRaises(ValueError):
            d27.verify(dict(self.report, rows=[[0, 0]]*6), self.old)

    def test_population_and_reporting_do_not_consume_extra_random_draws(self):
        for method in search.POLICIES:
            calls = []
            stream = search._population(method)
            logged = search._population(method, lambda f, parents: calls.append((f, parents)))
            score, seen = None, set()
            for i in range(300):
                f = stream.send(score)
                self.assertEqual(f, logged.send(score))
                self.assertNotIn(f, seen)
                self.assertEqual(f, lang.canonical(f))
                seen.add(f)
                score = (i % 7, len(f))
            if method == "guided":
                self.assertTrue(any(parents for f, parents in calls))
        with patch.object(search, "_fit", return_value=None):
            run = search.search(d27.ROWS, "guided", budget=5)
            self.assertEqual((run["attempts"], run["status"], run["winner"]), (5, "exhausted", None))
