"""Rebuild the two-cycle proof and audit its kernel-checked dependencies.

Run python3 -B claude/machines/audit_17169_cycles.py at the repository root.
No solver, downloaded data, or pre-built Lean modules are required.
"""
from pathlib import Path
import tempfile

import audit_17169 as weighted
import audit_families as families
from audit_families import require
import first_17169
import kernel_17169
import plateau_17169

MODULES = "DFA Tight First Last Cascade Chain Replay Table Cycles Time Eval Classification"
CHECKS = {
    "17169": "tight_sound first_sound last_sound last_realized Cascade.step_sound "
             "chain_sound plateau_of_check Cascade.Table.sound Cascade.rows_checked "
             "cycle_edges ten_can_fail time_score reaches_of_plateau periodic_iff_of_plateau "
             "fixed_iff_of_plateau period_five_iff_of_plateau layers_checked plateau "
             "plateau_iff reaches reaches_by_width periodic_iff fixed_iff period_five_iff "
             "recurrence_classification"
}


def main():
    for module in (weighted, first_17169, kernel_17169):
        require(module.DATA.read_text(encoding="utf-8") == module.lean_certificate(),
                f"Certificate differs in {module.DATA}")
    plateau_17169.replay()
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory)
        extra = " ".join("17169" + name for name in MODULES.split())
        families.build(path, weighted.MODULES + " " + extra)
        families.inspect_modules(path, weighted.MODULES.split(), weighted.CHECKS, "")
        families.inspect_modules(path, ["17169Classification"], CHECKS, "")
    print("17169 has exactly the fixed point 0 and the five-cycle 15, 30, 27, 60, 54.")


if __name__ == "__main__":
    main()
