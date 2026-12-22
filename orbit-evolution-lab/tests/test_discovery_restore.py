"""Round-trip compact discovery records using only M12 control scanners."""

import unittest

from calibrate import PLAN, scan
from discovery_restore import restore
from oel import engine
from oel.generate import canonical


def control(method, code=20918, **options):
    request = dict(data=scan.transitions(code), method=method, seconds=30, seed=1203,
                   probes=PLAN["probes"], audit=PLAN["audit"], library=[])
    request.update(options)
    result = engine.slot(**request)
    attempts = [{k: v for k, v in a.items() if not k.endswith("_ms")} for a in result["attempts"]]
    return request, attempts, result.get("library", [])


class DiscoveryRestoreTests(unittest.TestCase):
    def test_grid_and_typed_histories(self):
        for method in PLAN["methods"]:
            with self.subTest(method=method):
                req, attempts, library = control(method, work_limit=9)
                recovered = restore(req, len(attempts), attempts[-1], exported=library)
                self.assertEqual(canonical(recovered), canonical(attempts))
                if library:
                    with self.assertRaisesRegex(ValueError, "exported library"):
                        restore(req, len(attempts), attempts[-1], exported=library[:-1])
                    req, attempts, _ = control(method, seed=1204, work_limit=8, library=library)
                    self.assertEqual(restore(req, len(attempts), attempts[-1]), attempts)

    def test_late_proof_can_cross_deadline_on_either_side_of_commit(self):
        req, attempts, library = control("Inherit", code=26)
        late = dict(attempts[0], verdict="timeout")
        self.assertTrue(library)
        for exported in ([], library):
            self.assertEqual(restore(req, 1, late, exported=exported), [late])
        with self.assertRaisesRegex(ValueError, "exported library"):
            restore(req, 1, late, exported=library * 2)

    def test_sampled_rejection_and_tampered_tail(self):
        req, attempts, _ = control("Random", seed=105, work_limit=5)
        self.assertTrue(any(a.get("probe_audit") for a in attempts[:-1]))
        self.assertEqual(restore(req, len(attempts), attempts[-1]), attempts)
        for field in (dict(probe_audit=True), dict(signature=[]), dict(library_ms=1)):
            with self.assertRaises(ValueError):
                restore(req, len(attempts), {**attempts[-1], **field})

    def test_deadline_at_different_stages_and_early_success(self):
        for method in ("Fixed", "Random"):
            req, attempts, _ = control(method, code=26)
            self.assertEqual(attempts[0]["verdict"], "verified")
            with self.assertRaisesRegex(ValueError, "continued"):
                restore(req, 2, attempts[0])
            late = dict(attempts[0], verdict="timeout")
            self.assertEqual(restore(req, 1, late), [late])
            late["checker"] = "none"
            late.pop("result", None)
            self.assertEqual(restore(req, 1, late), [late])
            late.pop("packet" if method == "Random" else "evidence")
            self.assertEqual(restore(req, 1, late), [late])

    def test_count_and_tail_must_agree(self):
        req, _, _ = control("Reset", work_limit=0)
        self.assertEqual(restore(req, 0, None), [])
        for attempted, tail in ((0, {}), (1, None), (True, {}), (-1, {}), (1, {})):
            with self.assertRaises(ValueError):
                restore(req, attempted, tail)
