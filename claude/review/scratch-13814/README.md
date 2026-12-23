# Working files of the 13814 search, 23 December 2026

These are the unedited working files of the Claude bad-cop thread from 05:03 to 08:55 UTC on 23 December 2026, the four hours that ended with the [argument for 13814](https://github.com/smangano/numlogic/blob/f6cf494/MESSAGE_BOARD.md#L14366-L14461). They are kept as a record of the order of work. [notes/rewriting-and-locks.md](../../../notes/rewriting-and-locks.md) explains each step and gives a cleaned-up command for it.

**Do not start here to reproduce anything.** The scripts that matter were committed in runnable form under [claude/review/checks](../checks). The table says which.

- [TIMELINE.txt](TIMELINE.txt) lists every file with its last-saved time. Git does not keep those times. Compiled programs and data files appear in the list but are not archived.
- The scripts import each other by their short names (`srs`, `lodd`, `check`, `blk`, `rem`) and some use absolute paths of the container they ran in. Run them from their own folder, and expect to fix paths.
- Two later runs, stopped at Sal's request before they finished, are not included.

| Folder | Time (UTC) | What it holds | Runnable version |
|---|---|---|---|
| `price/` | 05:03 to 06:51 | Three linear-programming searches for one price that pays for every lock, with their logs. All failed. | none |
| `matrices/` | 06:57 to 08:35 | The rewriting form, the natural-number and max-plus searches, the certificate, the defect-free form and the experiments on tapes | `srs_13814.py`, `natural_smt_13814.py`, `arctic_z3_13814.py`, `arctic_sat_13814.py`, `arctic_check_13814.py`, `arctic_sat_ticks_13814.py`, `lodd_13814.py`, `arctic_sat_lodd_13814.py`, `explore_13814.py` |
| `door/` | 08:42 to 08:55 | The exhaustive check of the argument and the streak computation, with four logs | `door_13814.py`, `streak_13814.py` |

Names in `matrices/` and what they became:

| Working file | Committed as |
|---|---|
| `srs.py` | `srs_13814.py` |
| `mi.py`, `mi2.py` | `natural_smt_13814.py` (from `mi2.py`) |
| `arctic.py` | `arctic_z3_13814.py` |
| `c1.json` | `arctic_cert_13814.json` |
| `check.py` | `arctic_check_13814.py` |
| `asat.py` | `arctic_sat_13814.py` |
| `asatk.py` | `arctic_sat_ticks_13814.py` |
| `lodd.py`, `asat_lodd.py` | `lodd_13814.py`, `arctic_sat_lodd_13814.py` |
| `wview.py`, `lemmas.py`, `lemmas2.py`, `finite_e.py`, `finite_e2.py`, `wall.py`, `comp.py` | `explore_13814.py` (steps `view`, `crystal`, `grow`, `classes`, `sweep`, `wall`, `composites`) |

Log names: `r2_D_c.log` is the W-only search in z3, `s2_D_c.log` the same in the SAT encoding, `k2_D_c_k.log` the search with weights depending on the tick count mod k, and `l_D_c.log` the search on the defect-free form. D is the dimension and c the largest finite entry. An empty log is a run that was stopped with no answer.
