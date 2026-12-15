"""Rebuild the switch path lemmas, check axioms, and replay integer examples."""

import subprocess
import sys

from audit_alternative import ROOT, build

MODULES = """
Slow Pump Regular Toy ToyMinimal Five FiveArithmetic
Switch U UCell USparse PairCarry Returns Zero Tail FiveSamples Approach WindowOdds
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
anchor_shape positive_loop connected_suffices connected_examples
""".split()]
THEOREMS += ["SmallMachineTail." + t for t in """
odd_le affine Walk.append Walk.path of_path
""".split()]
THEOREMS += ["SmallMachineFiveSamples." + t for t in """
impossible_stride impossible impossible_short
""".split()]
THEOREMS += ["SmallMachineApproach." + t for t in """
Sparse.extend even_prefix path_constant sparse_limit approach_bound width at_anchor
no_bounded_tail connectors_25 connectors_35
""".split()]
THEOREMS += ["SmallMachineWindowOdds." + t for t in """
run_bound window final_window
""".split()]

if __name__ == "__main__":
    build(MODULES, THEOREMS, ("WindowOdds",))
    for name in ("switch_zero.py", "switch_approach.py"):
        subprocess.run([sys.executable, "-B", "claude-machines/" + name],
                       check=True, cwd=ROOT)
