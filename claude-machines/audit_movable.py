"""Check the movable-control proofs in a clean Lean build and replay the bounds."""

import subprocess
import sys

from audit_alternative import ROOT, build
from audit_returns import MODULES as DEPS

CHECKS = {
    "Alternating": """bump encode_digits place universal OneEach.digits move_digits
        movable first_odd forced unique""",
    "Guard": "consecutive no_four",
    "Spacing": "repair_bit repair_guard pair_lt heal_lt free_successor preserve reset",
    "Stream": """before delayed hit row_even row_odd row_step bound fixed free legal
        path readout stream""",
    "LongOdd": "launch_digits prelude entry exact_run run_path long_odd obstruction",
    "After": "odd_run after_odd",
    "Prelude": "even_prelude odd_prelude",
    "Surplus": "guard advance loading split_tally weighed after_tally positive",
    "Endpoints": "same_score from_free add_repair endpoints replace_tail",
}
MODULES = DEPS + "Launch Burst Recursive Program Place".split() + list(CHECKS)
THEOREMS = [f"SmallMachine{module}.{name}" for module, names in CHECKS.items()
            for name in names.split()]

if __name__ == "__main__":
    build(MODULES, THEOREMS, ("Alternating", "Prelude", "Endpoints"))
    for script in ("gain", "credit", "movable"):
        subprocess.run([sys.executable, "-B", f"claude-machines/switch_{script}.py"],
                       check=True, cwd=ROOT)
