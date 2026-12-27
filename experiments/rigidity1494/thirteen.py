"""Check or generate the depth-15 tree for the thirteen-state Lean proof.

The eight exceptional arrivals contain a common 67-label factor. Lean
checks both inclusion and the impossibility of deterministic coloring.
"""
from eleven import main
from twelve import SUFFIX

CORE = SUFFIX[:67]

if __name__ == "__main__":
    main(__doc__, 15, 16, 12, "Thirteen", "Thirteen", "thirteen", factor=CORE)
