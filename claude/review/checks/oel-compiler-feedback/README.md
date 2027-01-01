# Checks for the review of PR 172

Three transcripts whose proof fails on purpose. From `orbit-evolution-lab`, with a fresh journal each time:

    q=../claude/review/checks/oel-compiler-feedback
    python3 -B -S d2.py examine --attempt $q/price.json --journal /tmp/a.sqlite --search examples/d2/examiner/PriceSearch.lean
    python3 -B -S d2.py examine --attempt $q/magic.json --journal /tmp/b.sqlite --search $q/Magic.lean
    python3 -B -S d2.py examine --attempt $q/plain.json --journal /tmp/c.sqlite --search $q/Plain.lean

| Transcript | Check | Label | Why |
|---|---|---|---|
| price | the proved price rule, with its proof removed | `inconclusive` | true on 13 of 13 tables, but the finder has no witness on 21566 and 42390 |
| magic | `d = [[1]]`, which ignores the table | `review` | the finder hands `[[0]]` to the two growing tables |
| plain | the same check | `refuted` | the finder hands `[[1]]` to every table |

Run in the cloud container on 31 December 2026. No transcript earned credit.
