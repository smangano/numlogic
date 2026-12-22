"""Check raw discovery record replay on already solved control machines."""

from copy import deepcopy
import unittest
from unittest.mock import patch

from calibrate import PLAN, scan
from discovery_replay import check_slot
from oel import driver, engine, weighted_kernel


def request(method, code=20918, **settings):
    options = dict(data=scan.transitions(code), method=method, seconds=30, seed=1203,
                   probes=PLAN["probes"], audit=PLAN["audit"], library=[])
    return {**options, **settings}


class DiscoveryReplayTests(unittest.TestCase):
    def test_draws_ancestry_feedback_and_carry(self):
        for method in ("Directed", "Inherit"):
            req = request(method, work_limit=9)
            first = engine.slot(**req)
            self.assertTrue(first["library"])
            self.assertEqual(check_slot(req, first)["attempts"], 9)
            second = dict(req, library=first["library"], seed=1204)
            result = engine.slot(**second)
            check_slot(second, result)
            for key, value in (("parents", ["unexpected"]), ("signature", [-1]),
                               ("dependencies", ["stale"]), ("cost", -1)):
                changed = deepcopy(result)
                changed["attempts"][0][key] = value
                with self.assertRaises(ValueError):
                    check_slot(second, changed)
            result["library"].pop()
            with self.assertRaises(ValueError):
                check_slot(second, result)
        with self.assertRaises(ValueError):
            check_slot(dict(second, method="Reset"), result)

    def test_sampled_and_unsampled_failures(self):
        req = request("Random", seed=105, work_limit=5)
        result = engine.slot(**req)
        counts = check_slot(req, result)
        self.assertEqual((counts["audited"], counts["screened"]), (1, 1))
        for item in result["attempts"]:
            if "probe_audit" in item:
                item["probe_audit"] = not item["probe_audit"]
                with self.assertRaises(ValueError):
                    check_slot(req, result)
                item["probe_audit"] = not item["probe_audit"]
        with patch.object(driver, "_failure", return_value=None), self.assertRaises(ValueError):
            check_slot(req, result)

    def test_replay_cold_even_for_late_success(self):
        req = request("Random", code=26)
        result = engine.slot(**req)
        self.assertEqual(check_slot(req, result)["in_time"], 1)
        result.update(cpu_ms=31000, overrun_ms=1000, verdict="timeout")
        with self.assertRaises(ValueError):
            check_slot(req, result)
        result["attempts"][-1]["verdict"] = "timeout"
        with weighted_kernel.worker(["--generic-fd", "3,4,5,6,7", "unused"]):
            self.assertEqual(check_slot(req, result)["late"], 1)
        result["attempts"][-1]["packet"]["body"]["states"].pop()
        with self.assertRaises(ValueError):
            check_slot(req, result)

    def test_fixed_grid_checks_order_evidence_and_exhaustion(self):
        req = request("Fixed")
        result = engine.slot(**req)
        self.assertEqual(check_slot(req, result)["attempts"], 545)
        result["attempts"].pop()
        with self.assertRaises(ValueError):
            check_slot(req, result)
        req = request("Fixed", code=2574)
        result = engine.slot(**req)
        self.assertEqual(check_slot(req, result)["in_time"], 1)
        result["attempts"][0]["args"]["gap"] = 4
        with self.assertRaises(ValueError):
            check_slot(req, result)
