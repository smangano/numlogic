"""Check the scanner arguments for 13820 and 14247 with Lean 4.29.0.

Run python3 -B claude/machines/audit_run_readings.py from the repository root.
"""
import os
from pathlib import Path
import subprocess
import tempfile

import audit_families as families
import audit_17262
import audit_23649
import audit_three_tables
import audit_zero_runs
from audit_families import require
from show import dec, step


MODULES = ("13820", "13820Runs", "13820Sparse", "13820Boundary", "13820Six",
           "13820Cycles", "14247", "14247Image", "RunCensus")
CHECKS = {
    "13820": "flushes ones_add ones_snoc scan_ones zero_bit zeroA zeroB zeroC finish replace_second",
    "13820Runs": ("M_even M_odd W_end W_even W_odd_even W_odd_odd D_odd "
                  "D_even_even D_even_odd D_end_even D_end_odd"),
    "13820Sparse": "Sparse.prepend sparse_scan Sparse.drop sparse_tick initial scan_tail advance enter sparse_after",
    "13820Boundary": "boundary_hit boundary scan_width tick_width run_width",
    "13820Six": "six exit_one exit_three exit_five slide from_one from_three from_five returns",
    "13820Cycles": "from_W from_M reaches cycles",
    "14247": (
        "flushes value_gaps gaps_value value_dropBit scan_value tick_value "
        "gaps_tick gaps_run two_cycle six_cycle"
    ),
    "14247Image": ("raw_positive raw_triple valid_rewrite rewrite_rawInput raw_image_iff "
                   "valid_step step_inputGaps tick_preimage image_iff"),
    "RunCensus": "census_update all_removed",
}


def build(path):
    env = dict(os.environ, LEAN_PATH=str(path))
    for suffix in MODULES:
        name = "SmallMachine" + suffix
        subprocess.run(["lean", "-DwarningAsError=true", "-o", path / (name + ".olean"),
                        name + ".lean"], cwd=families.LEAN, env=env, check=True)
    root = subprocess.check_output(["lean", "--print-prefix"], cwd=families.LEAN, text=True)
    checker = Path(root.strip()) / "bin" / "leanchecker"
    subprocess.run([checker, "-v", *("SmallMachine" + m for m in MODULES)],
                   cwd=families.LEAN, env=env, check=True)


def gaps(x):
    """Lengths of the zero runs before successive ones in reading order."""
    return [len(s) for s in format(x, "b")[::-1].split("1")[:-1]]


def inspect(path):
    names = {"13820": "", "14247": "", "RunCensus": ""}
    for suffix, checks in CHECKS.items():
        key = suffix[:5] if suffix[:5].isdigit() else suffix
        names[key] += " " + checks
    rows, remaining, targets = families.inspect_modules(path, MODULES, names, """
open SmallMachineSlow SmallMachine14247 SmallMachineRegular
def sample (x : Nat) : List (List Nat) :=
  let gs := gaps x
  [[tick 13820 x, tick 14247 x, run 13820 x (width x)],
   gs, rewriteGaps gs, step gs, evolve gs 6, [preimage x]]
#eval toString ((List.range 1024).map sample)
#eval toString SmallMachineRunCensus.remaining
#eval toString SmallMachineRunCensus.remainingTargets
""")
    require(len(rows) == 1024, "Unexpected number of samples")
    a, b = dec(13820, 3), dec(14247, 3)
    for x, row in enumerate(rows):
        y = step(b, 3, x)
        raw = 2*y + b[0, x & 1][1]
        z = y
        for _ in range(5):
            z = step(b, 3, z)
        high = x
        for _ in range(x.bit_length()):
            high = step(a, 3, high)
        runs = format(high, "b").split("0") if high else [""]
        require(len(runs) <= 2 or (len(runs) == 3 and len(runs[1]) % 2 == 1),
                f"Two-zero entry failed at {x}")
        valid = all(len(r) % 3 != 2 for r in format(x, "b").split("0")[:-1])
        preimage, = row[-1]
        require((step(b, 3, preimage) == x) == valid, f"Image mismatch at {x}")
        expected = [[step(a, 3, x), y, high], gaps(x), gaps(raw), gaps(y), gaps(z)]
        require(row[:-1] == expected, f"Mismatch at {x}: {row[:-1]} != {expected}")
    print(len(rows), "inputs agree on ticks, two-zero entry, image, gaps and six-step evolution.")
    require(len(remaining) == 17 and len(targets) == 14, "Unexpected census")
    print(len(remaining), "open tables represented by", len(targets), "machines:", targets)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        families.build(root, " ".join(("321Arithmetic 321Runs", audit_zero_runs.MODULES,
                                       audit_17262.MODULES, audit_three_tables.MODULES,
                                       audit_23649.MODULES)))
        build(root)
        inspect(root)
