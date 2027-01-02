# What can drafts A and B of PR 178 prove?

- `heads.cpp`: for a reader of the low digits, computes the least head sets closed under a tick. Arguments: code, largest small reader, reader size bound, ticks. Panel run: `4 12 9`. Six main tables, 14031 and 18015: `5 16 12`. Caps: 12,000 reader states, 400,000 heads, heads at most 2^20.
- `shrink.cpp`: merges states of the seven-tick reader for 14247 (336 to 136 states), giving `reader14247.json`.
- `cert.py`: run from `orbit-evolution-lab` as `python3 -B -S ../claude/review/checks/oel-completion/cert.py A ../claude/review/checks/oel-completion/reader14247.json`. It sends draft A, unchanged, and the certificate through the examiner. It needs the examiner setup.
- `grow.cpp`: bits gained over the start width. Exhaustive to 13 bits, 3,000 random starts at 24 and 40 bits, 300 ticks.

Results (2 January 2027, cloud container)

- Of the 30 public tables only 14247 has a certificate in the range searched. Nothing for the six main tables, 14031 or 18015.
- `A 136 reader states, 237 rows, 2261 integers` / `A rule accepted` / `A every orbit of 14247 is bounded, accepted in Lean, 31 s`.
- The unshrunk 336-state certificate ran out of the examiner's 4 GiB.
- My layout for draft B on 14247 did not pass its check. Not pursued.
- Most bits gained at 40-bit starts: 14247 5, 5022 5, 10134 5, 17169 5, 2469 6, 14235 7, 28935 7, the other 23 tables 10 or more.
