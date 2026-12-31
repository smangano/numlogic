"""Negative controls beyond the report comparison, with no external bound."""

from copy import deepcopy
import unittest

from oel import d217lean, d220search, d221, d221lean, weighted_kernel


class BadReader(unittest.TestCase):
    def test_kernel_rejects_gain_and_empty_tail_changes(self):
        data = d221.check()
        task, plan = d221.inputs()
        args = d220search.search(task["rows"], plan)["args"]
        with weighted_kernel._workspace() as (_, build, check):
            d217lean.prepare(task, args, plan, build, check, credit=True)
            build("D221Reduction", (d221.ROOT.parent / "claude/review/checks/oel-roadmap/Depth.lean").read_bytes())
            build("D221Reader", (d221.ROOT / "lean/D221Reader.lean").read_bytes())
            bad = deepcopy(data)
            bad["arms"]["finite"]["fits"][0]["gain"] += 1
            # Make the finite reader pay for a written high zero. Its
            # three-step path now works for gain 3 but the empty tail fails.
            unpadded = deepcopy(bad)
            unpadded["arms"]["finite"]["fits"][0]["edges"][2] = 1
            for name, changed in (("BadGain", bad), ("BadEmptyTail", unpadded)):
                with self.subTest(name=name):
                    with self.assertRaisesRegex(RuntimeError, "decide.*(failed|proved that the proposition)"):
                        build(name, d221lean.render(changed).encode())
