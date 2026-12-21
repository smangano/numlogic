"""Rebuild and kernel-replay the position proof for 17262 and its transfers.

Run python3 -B claude/machines/audit_17262.py from the root with Lean 4.29.0.
"""
from pathlib import Path
import os
import subprocess
import tempfile

import audit_families as families
from audit_families import require
import audit_zero_runs
from show import dec, step

MODULES = "17262Arithmetic 17262Descent 17262Classification 17262"
CHECKS = {
    "17262": (
        "flushes zero even odd positive evenOnes_iff descent potential_eq mask_eq_cost "
        "mask_drop potential_drop potential_width twice_iff fixed_iff "
        "period_two_iff periodic_iff run_positive reaches settles settles_width return_iff tick25803 run25803 tick13173 "
        "run13173 repeat13173 family census_update"
    ),
    "Factors": "checked Factor.tick_eq Factor.run_eq",
}


def replay(path):
    root = subprocess.check_output(["lean", "--print-prefix"], cwd=families.LEAN, text=True)
    checker = Path(root.strip()) / "bin" / "leanchecker"
    subprocess.run([checker, "-v", *("SmallMachine" + m for m in MODULES.split())],
                   cwd=families.LEAN, env=dict(os.environ, LEAN_PATH=str(path)), check=True)


def potential(x):
    return sum(i + 1 for i in range(x.bit_length()) if not ((x >> i) & 1))


def mask(x):
    return (1 << x.bit_length()) - 1 - x


def period_two(x):
    return x > 0 and all((x >> i) & 1 for i in range(0, x.bit_length(), 2))


def inspect(path):
    rows, = families.inspect_modules(path, ["17262"], CHECKS, """
open SmallMachine17262 SmallMachineSlow
def sample (x : Nat) : List Nat :=
  [tick 17262 x, run 17262 x 2, mask x, potential x, run 17262 x (potential x),
   tick 13173 x, tick 25803 x]
#eval toString ((List.range 1024).map sample)
""")
    require(len(rows) == 1024, "Unexpected number of samples")
    table, lifted, copy = (dec(code, 3) for code in (17262, 13173, 25803))
    for x, row in enumerate(rows):
        y = step(table, 3, x)
        z = step(table, 3, y)
        bound = potential(x)
        final = x
        for _ in range(bound):
            final = step(table, 3, final)
        high, same = step(lifted, 3, x), step(copy, 3, x)
        expected = [y, z, mask(x), bound, final, high, same]
        require(row == expected, f"Lean mismatch at {x}: {row} != {expected}")
        require(high // 2 == step(table, 3, x // 2) and same == y,
                f"Projection mismatch at {x}")
        require((y == x) == (x == 0) and (z == x and y != x) == period_two(x),
                f"Cycle classification mismatch at {x}")
        require(mask(y) <= mask(x) and potential(y) <= bound, f"Rank increased at {x}")
        if z != x:
            require(mask(y) < mask(x) and potential(y) < bound, f"Missing descent at {x}")
        w = x.bit_length()
        require(bound <= w * (w - 1) // 2, f"Width bound failed at {x}")
        require(final == 0 if x == 0 else period_two(final), f"Deadline failed at {x}")
    print(len(rows), "inputs agree on ticks, projections, ranks, two-cycles and deadlines.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory)
        families.build(path, "321Arithmetic 321Runs " + audit_zero_runs.MODULES + " " + MODULES)
        replay(path)
        inspect(path)
