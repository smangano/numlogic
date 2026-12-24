# Prover runs on 14247, 24 December 2026

Tools: Docker images of the Termination Competition 2026 from
https://zenodo.org/records/22045824 (`matchbox.tar.gz`, `mnm.tar.gz`,
`aprove_full_run.tar.gz`), unpacked layer by layer and run under `chroot` with
the competition command `solver --timeout=T --category=C FILE`. Machine: 4
cores, 15 GB. Matchbox heap cut from 18 GB to 8 or 9 GB, MultumNonMulta from
15 GB to 6 GB.

| Problem | Question | Matchbox tc26 | MultumNonMulta 3.25 | AProVE 26 |
|---|---|---|---|---|
| `bits_seq.srs` (39 rules) | termination | MAYBE, 300 s | no answer, 300 s | not run with solvers |
| `code_seq.srs` (40 rules) | termination | stopped by me at 11 of 25 min, no answer | not run | not run |
| `blocks_seq.srs` (57 rules) | termination | MAYBE, 600 s; an earlier 900 s run was killed at the memory limit after its last timeouts | no answer, 600 s; an earlier run was killed at the memory limit | no answer, 600 s; one of its SAT calls may have been killed at the memory limit |
| `blocks_rel_unused.srs` (25 rules, 7 strict) | relative termination | MAYBE, 600 s | MAYBE, 300 s | no answer, 600 s |
| `code_rel_g100.srs` | relative termination | MAYBE, 100 s (older file without the eraser) | not run | not run |

One at a time per rule, 60 s, Matchbox, strict rule one of `Sa Pa Pb Ha Hb Hc taa`:
MAYBE seven times.

"No answer" means the process ended at its time limit without printing YES,
NO or MAYBE. Nothing here is a proof of non-termination or of anything else.
