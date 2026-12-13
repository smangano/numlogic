# Prover batch on residue classes mod 8 and mod 16

Prover `github.com/emreyolcu/rewriting-collatz` at `8937dfb`, CaDiCaL rel-1.5.2, job list `jobs-mod16.tsv` (20 classes, 10 templates each, `-any -work 1`). Run 2026-12-13 on two machines. The raw summaries and logs are on those machines (`~/ai/numlogic-lenses/claude-lenses/results/` on the Mac Studio, `~/collatz-lenses/claude-lenses/results/` on neo); this file records the counts as read from them.

| Machine | Limit per job | UNSAT | TIMEOUT | QED |
| --- | --- | --- | --- | --- |
| Mac Studio (8 parallel) | 1800 s | 179 | 19 | 2 |
| neo (100 parallel, 3 to 10 times slower per job) | 3600 s | 176 | 22 | 2 |

Proved (QED), on both machines, by `-i arctic -d 3 -rw 12` only:

| Class | Studio | neo |
| --- | --- | --- |
| 6 mod 16 | 149.6 s | 891.2 s |
| 12 mod 16 | 120.4 s | 1224.6 s |

Per class, UNSAT / TIMEOUT / QED out of ten templates:

| Class | Studio | neo |
| --- | --- | --- |
| 0, 1, 5 mod 8 | 9 / 1 / 0 | 8 / 2 / 0 |
| 7 mod 8 | 8 / 2 / 0 | 8 / 2 / 0 |
| 6, 12 mod 16 | 9 / 0 / 1 | 9 / 0 / 1 |
| each of 0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15 mod 16 | 9 / 1 / 0 | 9 / 1 / 0 |

- The timeout in every unproved class is `arctic d3 rw12`. `natural d3 rw11` also timed out for 7 mod 8 on both machines and for 0, 1, 5 mod 8 on neo only (UNSAT on the Studio).
- Controls with the same setup: the authors' proofs for 2, 3, 4, 6 mod 8 reproduce on the cloud container, the Studio and neo.
- Homebrew CaDiCaL 3.1.0 made the prover reject its own arctic interpretations; all results here use rel-1.5.2.

The second list `jobs-mod16-deep.tsv` (144 jobs, larger templates, 7200 s) was still running on neo when this was written.
