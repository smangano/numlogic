"""Rebuild and replay the four classifications with Lean 4.29.0.

Run python3 -B claude/machines/audit_zero_runs.py from the project root.
"""
from pathlib import Path
import os
import subprocess
import tempfile

import audit_families as families
from show import dec, step

MODULES = "ZeroContraction Ones 25902Factors ZeroClassification ZeroRuns"
CHECKS = {
    "ZeroRuns": (
        "contraction positive runs_bound ones_eq zero_run_iff pair_images "
        "even_fixed odd_fixed even_image odd_image tick10257 run10257 tick13377 run13377 "
        "zero_free class25902 class10257 class13377 class28350 example16 "
        "Classification.cycles family census_update"
    ),
    "Factors": "checked Factor.tick_eq Factor.run_eq",
}
CODES = (25902, 10257, 13377, 28350)


def replay(path):
    root = subprocess.check_output(["lean", "--print-prefix"], cwd=families.LEAN, text=True)
    checker = Path(root.strip()) / "bin" / "leanchecker"
    subprocess.run([checker, "-v", *("SmallMachine" + m for m in MODULES.split())],
                   cwd=families.LEAN, env=dict(os.environ, LEAN_PATH=str(path)), check=True)


def longest(x):
    return max(map(len, format(x, "b").split("1"))) if x else 0


def fixed(code, x):
    if not x:
        return code != 13377
    odd_length = code in (13377, 28350)
    return (x & (x + 1)) == 0 and x.bit_length() % 2 == odd_length


def inspect(path):
    samples, = families.inspect_modules(path, ["ZeroRuns"], CHECKS, """
open SmallMachineZeroRuns SmallMachineSlow
def sample (c x : Nat) : List Nat :=
  let t := if c = 13377 then highDeadline x else deadline x
  [tick c x, t, run c x t]
#eval toString ([25902,10257,13377,28350].map fun c => (List.range 1024).map (sample c))
""")
    families.require(len(samples) == len(CODES), "Unexpected machine count")
    for code, rows in zip(CODES, samples):
        table = dec(code, 3)
        families.require(len(rows) == 1024, f"Missing rows for {code}")
        for x, row in enumerate(rows):
            bound = longest(x // 2 if code == 13377 else x) + 1
            first = step(table, 3, x)
            y = first
            for _ in range(bound - 1):
                y = step(table, 3, y)
            families.require(row == [first, bound, y], f"Lean mismatch for {code} at {x}")
            families.require((first == x) == fixed(code, x), f"Fixed set for {code} at {x}")
            families.require(fixed(code, y) and step(table, 3, y) == y,
                             f"Deadline for {code} at {x}")
        print(f"{code}: {len(rows)} steps, fixed-point tests and deadline checks agree.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory)
        families.build(path, "321Arithmetic 321Runs " + MODULES)
        replay(path)
        inspect(path)
