"""Rebuild the short-loop theorem and reconstruct its certificates."""
from audit_alternative import build
from audit_returns import MODULES as DEPS
from switch_cover import OUT, render

MODULES = DEPS[:DEPS.index("Tail")+1] + ["LoopCheck", "LoopData", "LoopCover"]
CHECKS = {
    "LoopCheck": "small actual legal sound short lift positive",
    "LoopCover": "checked complete small nine positive_loop",
}
THEOREMS = [f"SmallMachine{module}.{name}" for module, names in CHECKS.items()
            for name in names.split()]

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions to check the data.")
    assert OUT.read_text() == render()
    build(MODULES, THEOREMS, ("LoopCover",))
