"""Clean build, kernel replay and independent scanner checks for five tables.

Run python3 -B claude/machines/audit_three_tables.py from the repository root.
"""
import os
from pathlib import Path
import subprocess
import tempfile

import audit_17262
import audit_families as families
import audit_zero_runs
from audit_families import require
from show import dec, step


MODULES = "AlternatingTail 10134 TableCensus"
CHECKS = {
    "AlternatingTail": "flushes scan_pairs initial advance alternating return_pair settles deadline family",
    "10134": (
        "flushes raw_zero raw_even raw_odd value_parse value_resume value_retile "
        "triples_resume triples_retile canonical_parse canonical_retile unique parse_tick "
        "le_gap gap_resume gap_retile value_lt count_invariant gap_bound raw_bound bounded cycles"
    ),
    "Factors": "checked Factor.run_eq",
    "TableCensus": "run2469 run14235 cycles_of_factor cycles2469 cycles14235 family census_update",
}


def replay(path):
    prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=families.LEAN, text=True)
    checker = Path(prefix.strip()) / "bin" / "leanchecker"
    subprocess.run([checker, "-v", *("SmallMachine" + m for m in MODULES.split())],
                   cwd=families.LEAN, env=dict(os.environ, LEAN_PATH=str(path)), check=True)


def tile_stats(raw):
    """Parse the emitted integer, independently of Lean's input parser."""
    count = longest = zeros = 0
    while raw:
        if raw & 1:
            require(raw & 7 in (5, 7), "Invalid triple in raw output")
            count += 1
            zeros = 0
            raw >>= 3
        else:
            zeros += 1
            longest = max(longest, zeros)
            raw >>= 1
    return count, longest


def inspect(path):
    rows, remaining, targets = families.inspect_modules(path, ["TableCensus"], CHECKS, """
open SmallMachineSlow SmallMachineRegular SmallMachine10134
def sample (x : Nat) : List Nat :=
  let n := width x
  let times := fun c => [run c x n, run c x (n+1), run c x (n+3)]
  [n] ++ times 14252 ++ times 9450 ++
    [raw x, triples (parse x), gap 0 (parse x), value (retile (parse x)),
     tick 2469 x, tick 14235 x]
#eval toString ((List.range 1024).map sample)
#eval toString SmallMachineTableCensus.remaining
#eval toString SmallMachineTableCensus.remainingTargets
""")
    require(len(rows) == 1024, "Unexpected number of samples")
    tables = {c: dec(c, 3) for c in (14252, 9450, 10134, 2469, 14235)}

    def tick(c, x):
        return step(tables[c], 3, x)

    def raw(x):
        return 2 * tick(10134, x) + tables[10134][0, x & 1][1]

    for x, row in enumerate(rows):
        n = x.bit_length()
        expected = [n]
        for c in (14252, 9450):
            orbit = [x]
            for _ in range(n + 3):
                orbit.append(tick(c, orbit[-1]))
            require(orbit[n+1] == orbit[n+3], f"Deadline failed for {c} at {x}")
            word = orbit[n]
            while word:
                require(word & 3 == 2, f"Nonalternating tail for {c} at {x}")
                word >>= 2
            expected.extend((orbit[n], orbit[n+1], orbit[n+3]))
        y = raw(x)
        z = raw(y >> 1)
        count, gap = tile_stats(y)
        count2, gap2 = tile_stats(z)
        require(count2 == count and gap2 <= max(1, gap), f"Tile invariant failed at {x}")
        expected.extend((y, count, gap, z))
        for c, shift in ((2469, 1), (14235, 2)):
            image = tick(c, x)
            require(image >> shift == tick(10134, x >> shift), f"Projection failed for {c} at {x}")
            expected.append(image)
        require(row == expected, f"Lean mismatch at {x}: {row} != {expected}")
    require(len(remaining) == 21 and len(targets) == 16 and set(targets) <= set(remaining),
            "Unexpected census")
    require(set(tables).isdisjoint(remaining), "A proved table is still open")
    print(len(rows), "inputs agree on alternating tails, deadlines, tiles and both projections.")
    print(len(remaining), "open tables represented by", len(targets), "machines:", targets)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory)
        families.build(path, " ".join(("321Arithmetic 321Runs", audit_zero_runs.MODULES,
                                       audit_17262.MODULES, MODULES)))
        replay(path)
        inspect(path)
