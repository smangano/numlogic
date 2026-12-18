"""Build the recursive parity proofs in isolation, then replay the constructions."""

import subprocess
import sys

from audit_alternative import ROOT, build
from audit_returns import MODULES as DEPS

MODULES = DEPS + "Launch Burst Recursive Program Place Isolated".split()
CHECKS = {
    "Launch": "coast launch from_zero raised",
    "Burst": "Bursts.path burst",
    "Recursive": """growth increases lift change exact_index exact_X room scale target
        launch_value accessible strict_gap gap programmed connectors_45""",
    "Program": """actual_bit first_difference index_step branches schedule_size
        schedule_increases schedule_bit prescribe""",
    "Place": "write_digits Digits.pad three_bits placed universal repeat_at_width",
    "Isolated": """closed inaccessible positive shape isolated Odd.closed Odd.inaccessible
        Odd.positive Odd.shape Odd.isolated Odd.five_mod_ten""",
}
THEOREMS = [f"SmallMachine{module}.{name}" for module, names in CHECKS.items()
            for name in names.split()]

if __name__ == "__main__":
    build(MODULES, THEOREMS, ("Place", "Isolated"))
    subprocess.run([sys.executable, "-B", "claude/machines/switch_recursive.py"],
                   check=True, cwd=ROOT)
