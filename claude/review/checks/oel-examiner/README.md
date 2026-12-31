# A bare submission to the rule examiner

`rule.json` is a price rule written from scratch, using only the examiner's basic library (no `OELPrice`, no `ExamControls`).
One tick, a reader with at most three states, natural-number charges, fees and credits. It is a weaker relative of the known
price rule, not a new idea. `find.py` found the integers by linear programming (scipy); `evidence/` holds one file per table.

From `orbit-evolution-lab`, with Lean 4.29.0 in elan and bubblewrap installed:

    for f in ../claude/review/checks/oel-examiner/evidence/*.json; do
      python3 -B -S d2.py examine --rule ../claude/review/checks/oel-examiner/rule.json --evidence $f; done

Result on 31 December 2026 (cloud container): the rule is accepted, all 13 tables return `proved` with credit, and the 11502
file with one credit lowered by one is rejected. Rule digest 8b897fd6770bd4793b42103be7a702cc8acf07e34d86b350eb7c9f1d0164f5c0.
