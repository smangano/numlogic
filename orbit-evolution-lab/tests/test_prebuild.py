"""Audit reusing generic Lean dependencies in a trusted calibration."""

import json
import os
import subprocess
import sys
import unittest
from unittest.mock import patch

from oel import weighted
from oel import weighted_kernel as kernel


ROWS = ((1, 0), (1, 0), (2, 1), (2, 1), (2, 0), (2, 0))
WIDTH = dict(weights=[1], first=[], last=[], delay=0, gap=1, extra=0)


class PrebuildTests(unittest.TestCase):
    def test_default_is_cold_and_no_path_can_select_a_build(self):
        with patch.dict(os.environ, {"LEAN_PATH": "/tmp", "OEL_GENERIC": "/tmp"}):
            with kernel.worker([]):
                self.assertEqual(kernel.pass_fds(), ())
                self.assertEqual(kernel.worker_args(), [])
        for args in (["/tmp"], ["--generic-fd", "3,3,3,3,3", "x"],
                     ["--generic-fd", "0,1,2,3,4", "x"]):
            with self.assertRaises(RuntimeError), kernel.worker(args):
                self.fail("invalid prebuild transport accepted")

    def test_trusted_subprocess_and_binding(self):
        evidence = weighted.produce(ROWS, WIDTH)
        with kernel.prebuild() as info:
            self.assertEqual(info["modules"], list(kernel._MODULES))
            self.assertEqual(len(kernel.pass_fds()), 5)
            for fd in kernel.pass_fds():
                self.assertEqual(os.fstat(fd).st_nlink, 0)
                with self.assertRaises(OSError):
                    os.write(fd, b"unexpected")
            command = [sys.executable, "-B", "-c", """
import json, sys
from oel import weighted, weighted_kernel
with weighted_kernel.worker(sys.argv[1:]):
    weighted.check(*json.load(sys.stdin))
""", *kernel.worker_args()]
            result = subprocess.run(command, input=json.dumps([ROWS, WIDTH, evidence]),
                                    pass_fds=kernel.pass_fds(), capture_output=True, text=True)
            self.assertEqual(result.returncode, 0, result.stderr)
            # Prior success must never substitute for checking a fresh claim.
            with self.assertRaisesRegex(ValueError, "Lean rejected"):
                weighted.check(ROWS, WIDTH, dict(evidence, small=True))
            with kernel.worker([*kernel.worker_args()[:2], "0"*64]):
                with self.assertRaisesRegex(RuntimeError, "objects differ"):
                    weighted.check(ROWS, WIDTH, evidence)
            with patch.dict(kernel._MODULES, {"SmallMachineCost": "0"*64}):
                with self.assertRaisesRegex(RuntimeError, "dependency audit"):
                    weighted.check(ROWS, WIDTH, evidence)
            with kernel.worker([]):
                self.assertFalse(kernel.pass_fds())
            self.assertEqual(kernel.worker_args()[-1], info["sha256"])
        self.assertFalse(kernel.pass_fds())
