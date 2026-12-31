# Checks for the review of PR 171

`Spare.lean` is Codex's `PriceSearch.lean` with one added line, `let spare := 0`. From `orbit-evolution-lab`:

    python3 -B -S d2.py examine --rule ../claude/review/checks/oel-examiner/rule.json \
      --search ../claude/review/checks/oel-examiner-search/Spare.lean --table 11502

returns `rejected`: "unused variable `spare`". Without that line the same command returns `proved`.

`easy.py` (run it from `orbit-evolution-lab` with `python3 -B -S`) prints the worst growth of the width over one and two ticks and of
the number of ones over one tick, for inputs below 2^14. Every intermediate table widens by 1 and 2.
