"""Exercise the timed screen and its independent archive checks."""

from collections import Counter
from copy import deepcopy
import random
import unittest
from unittest.mock import patch

from audit_calibration import check_probe
import calibrate
from oel import driver, engine
from oel.generate import Search, proposal, replace
from oel.scanner import table


def sampler():
    return engine.ProbeAudit(1203, calibrate.PLAN["audit"])


class ScreeningTests(unittest.TestCase):
    def setUp(self):
        _, claim, self.good = next(calibrate.references())
        self.rows = table(claim["rows"])
        self.bad = replace(self.good, [1, 1, 2, 1, 2], ["b", 1])

    def test_one_in_each_hundred_and_no_packets_for_skips(self):
        live, archive = sampler(), sampler()
        counts = Counter()
        with patch.object(driver, "produce", wraps=driver.produce) as producer:
            for i in range(200):
                a = proposal(self.bad)
                engine.evaluate_proposal(self.rows, a, [86], audit=live)
                self.assertEqual(a["failed_seed"], 86)
                check_probe(self.rows, [86], archive, a, counts)
                if i % 100 == 99:
                    self.assertEqual(producer.call_count, (i+1)//100)
        self.assertEqual(counts, {"screened": 198, "audited": 2})
        tampered = deepcopy(a)
        tampered["probe_audit"] = not a["probe_audit"]
        replay = sampler()
        for _ in range(199):
            replay.select()
        with self.assertRaisesRegex(ValueError, "wrong audit draw"):
            check_probe(self.rows, [86], replay, tampered, Counter())

    def test_mismatch_aborts_even_when_audit_is_late(self):
        live = sampler()
        with patch.object(live, "select", return_value=True), \
             patch.object(engine, "cpu", side_effect=[0, 0, 0, 0, 0, 0, 5, 5, 6]), \
             patch.object(engine, "isolated", return_value=dict(verdict="verified", checker="finite")):
            with self.assertRaisesRegex(RuntimeError, "witness and replay disagree"):
                engine.evaluate_proposal(self.rows, proposal(self.bad), [86], deadline=1, audit=live)

    def test_only_supported_failures_consume_draws(self):
        live = sampler()
        good = proposal(self.good)
        engine.evaluate_proposal(self.rows, good, [86], audit=live)
        self.assertEqual(good["result"]["verdict"], "verified")
        other = proposal(["main", ["forall", ["eq", ["n", 0], ["n", 1]]]])
        engine.evaluate_proposal(self.rows, other, [86], audit=live)
        self.assertEqual(other["verdict"], "unsupported")
        self.assertEqual(live.n, 0)

    def test_alternate_25902_proof_from_claudes_random_stream(self):
        search = Search("Random", random.Random(1203))
        for _ in range(27):
            item = search.draw()
        self.assertEqual(item["tree"], ["main", ["return",
            ["num", ["map", ["xor", ["b", 1], ["bit"]]]], ["n", 1], ["n", 1]]])
        rows = table(calibrate.scan.transitions(25902))
        engine.evaluate_proposal(rows, item, calibrate.PLAN["probes"], audit=sampler())
        self.assertEqual(item["verdict"], "verified")
        self.assertEqual(item["checker"], "finite")
        self.assertEqual(len(item["packet"]["body"]["states"]), 28)
