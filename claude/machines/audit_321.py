"""Rebuild the proof for 321 and its two transfers, then check the axiom lists.

Run from the repository root with Python 3 and Lean 4.29.0.
"""
from pathlib import Path
import tempfile

import audit_families as families
from show import dec, step

CHECKS = {
    "321": (
        "arithmetic unique positive trailing_le trailing_drop longest_width drop_pair "
        "contraction double_zero "
        "digits_iff tick_encode encode_injective Digits.step Digits.twice Digits.ne "
        "mem_representatives one_representative representatives_count unbounded_representatives "
        "enters runs_bound deadline_width reaches reaches_by_width settles periodic_iff fixed_iff "
        "period_two_iff positive_tail recurrence_classification example16 no_escape family census_update"
    ),
    "Families": "reduced",
    "Factors": "equivalent gate_equivalent",
}


def inspect(path):
    rows, = families.inspect_modules(path, ["321"], CHECKS, """
open SmallMachine321 SmallMachineSlow
#eval toString ((List.range 1024).map fun x => [trailing x, longest x, deadline x, tick 321 x])
""")
    table = dec(321, 3)
    families.require(len(rows) == 1024, "Unexpected number of samples")
    for x, row in enumerate(rows):
        runs = format(x, "b").split("1") if x else [""]
        longest = max(map(len, runs))
        expected = [len(runs[-1]), longest, max(1, longest) if x else 0, step(table, 3, x)]
        families.require(row == expected, f"Input {x}: {row} != {expected}")
    print(len(rows), "binary run counts, deadlines and decoded steps agree.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory)
        families.build(path, "321Arithmetic 321Runs 321Digits 321Classification 321")
        inspect(path)
