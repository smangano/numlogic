"""Rebuild the switch path lemmas, check axioms, and replay integer examples."""

import subprocess
import sys

from audit_alternative import ROOT, build

MODULES = """
Slow Pump Regular Toy ToyMinimal Five FiveArithmetic
Switch U UCell USparse PairCarry Returns Zero
""".split()
THEOREMS = ["SmallMachinePairCarry." + t for t in """
low_step high high_low high_cell first_support_iff allowed_iff second_support
first_coeff second_zero second_coeff pair_iff
""".split()]
THEOREMS += ["SmallMachineReturns." + t for t in """
Path.copies join detour even_exit odd_exit exit_zero negative_of_hits_zero
""".split()]
THEOREMS += ["SmallMachineZero." + t for t in """
records idle one_odd blocks positive_suffices via_detour
certified five_positive eight_positive six_joined
positive_loop connected_suffices connected_examples
""".split()]

if __name__ == "__main__":
    build(MODULES, THEOREMS, ("Zero",))
    subprocess.run([sys.executable, "-B", "claude-machines/switch_zero.py"],
                   check=True, cwd=ROOT)
