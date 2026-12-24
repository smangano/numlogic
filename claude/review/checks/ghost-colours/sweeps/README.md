# Reader sweeps, run once on 24 December 2026

Each line is one run of `../dlp.py START WINDOW LANGUAGE BELOW ABOVE` (see the header of that file). They are kept as
evidence for the board entry and are not re-run by `run_cert.sh`. Runs that were stopped by hand are left out.

| File | What was swept |
|---|---|
| `pair_K8_readers.log` | 13815 (A) and 40374 (C) on the invariant language K8, windows 1 to 5, 23 readers from below and 6 from above. This is where the first counts appeared. |
| `13815_K8_larger.log` | 13815 on K8 with larger readers, windows 4 to 6. |
| `13815_all_tapes.log` | 13815 on all tapes, windows 5 to 8. |
| `pair_all_tapes_sizes.log` | Both machines on all tapes, windows 3 to 6, with the number of reader states and weights of each run. |
| `gray_readers.log` | Running parity (Gray decoding) joined with scanner copies at the sizes where counts appear. |
| `other_machines_first.log`, `other_machines.log` | 14247, 1494, 14031, 13814 and 40338 on all tapes: 670 runs, none feasible. |
