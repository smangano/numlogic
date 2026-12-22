"""Rebuild the 23649 state-price proof and both transfers with Lean 4.29.0.

Run python3 -B claude/machines/audit_23649.py from the repository root.
"""
import os
from pathlib import Path
import subprocess
import tempfile

import audit_families as families
from audit_families import require
from show import dec, step

MODULES = "23649 23649Family"
CHECKS = {
    "23649": (
        "flushes price_zero price_step width_le_price padded ending edge first "
        "scan_bound credit_attained nonincrease run_price width_bound run_bound cycles "
        "no_escape affected family"
    ),
    "Families": "reduced",
    "Factors": "gate_equivalent",
}


def replay(path):
    root = subprocess.check_output(["lean", "--print-prefix"], cwd=families.LEAN, text=True)
    checker = Path(root.strip()) / "bin" / "leanchecker"
    subprocess.run([checker, "-v", *("SmallMachine" + m for m in MODULES.split())],
                   cwd=families.LEAN, env=dict(os.environ, LEAN_PATH=str(path)), check=True)


def price(table, q, x):
    """Claude's rule on the canonical low-first word, including the end charge."""
    total = 0
    for i in range(x.bit_length()):
        b = (x >> i) & 1
        total += 1 if b else (2, 3, 2)[q]
        q = table[q, b][0]
    return total + q


def inspect(path):
    rows, = families.inspect_modules(path, ["23649Family"], CHECKS, """
open SmallMachine23649 SmallMachineSlow SmallMachineRegular
def sample (x : Nat) : List Nat :=
  let y := tick 23649 x
  [price 0 x, price 1 x, price 2 x, y, price 0 y, width y,
   tick 11502 x, tick 28940 x]
#eval toString ((List.range 1024).map sample)
""")
    require(len(rows) == 1024, "Unexpected number of samples")
    table, a, b = (dec(c, 3) for c in (23649, 11502, 28940))
    for x, row in enumerate(rows):
        y = step(table, 3, x)
        prices = [price(table, q, x) for q in range(3)]
        after = price(table, 0, y)
        expected = prices + [y, after, y.bit_length(), step(a, 3, x), step(b, 3, x)]
        require(row == expected, f"Lean mismatch at {x}: {row} != {expected}")
        require(y.bit_length() <= after <= prices[0], f"Price bound failed at {x}")
    print(len(rows), "inputs agree on the three starting prices, all three ticks and the bound.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory)
        families.build(path, MODULES)
        replay(path)
        inspect(path)
