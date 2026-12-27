"""Check or generate the depth-14 tree for the twelve-state Lean proof.

The three exceptions share a suffix, checked in Lean at each occurrence.
See also SmallMachine1494SymbolicCore for its coloring obstruction.
"""
from eleven import main

SUFFIX = "123323210202303021200233002100022333232300212210223030300021021202323"

if __name__ == "__main__":
    main(__doc__, 14, 14, 11, "Twelve", "Twelve", "twelve", SUFFIX)
