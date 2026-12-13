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

## Deeper list on neo

`jobs-mod16-deep.tsv`: the 18 unproved classes (0, 1, 5, 7 mod 8 and the fourteen mod 16), eight larger templates, 7200 s per job, 100 in parallel, 16:24 to 20:24 UTC. Result: 21 UNSAT, 123 TIMEOUT, no QED, no PARTIAL.

| Template | UNSAT | TIMEOUT |
| --- | --- | --- |
| natural d4 rw4 | 3 (13, 14, 15 mod 16) | 15 |
| natural d4 rw7 | 0 | 18 |
| natural d5 rw3 | 0 | 18 |
| arctic d4 rw5 | 0 | 18 |
| arctic d4 rw12 | 0 | 18 |
| arctic d5 rw4 | 0 | 18 |
| tropical d3 rw12 | 0 | 18 |
| tropical d4 rw4 | 18 | 0 |

This list is mostly inconclusive: a timeout says nothing, and neo is several times slower per job than the Studio. Only tropical d4 rw4 is ruled out for all 18 classes.

## Retry of the first list's timeouts on the Studio

The 19 jobs that timed out at 1800 s, rerun with a 14400 s limit. `7mod8-nat-d3-rw11` returned UNSAT after 2946 s, so every non-arctic template of the first list is a definite UNSAT for all 18 unproved classes. The 18 `arctic d3 rw12` jobs all hit the 14400 s limit without an answer. So for the 18 unproved classes that template is undecided after four hours each, and it is the only template of the first list not ruled out.
