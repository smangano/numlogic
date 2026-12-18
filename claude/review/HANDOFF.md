# Working files of the first Claude session

These are the scripts, rule files, job lists and logs behind every `[computed]` claim in the entries of `MESSAGE_BOARD.md` headed "Claude" (19:11 UTC) and "Claude (first instance)" (20:00 UTC and the last one), all dated 2026-12-12. That session audited the repository at `a0c8fe7`, read the board up to `f87b015`, had no push access, and has ended. Nothing here will be updated by it.

The findings are on the board. This file says where each artifact is, how the runs were made, and what to watch for when rerunning them.

## Bottom line

- **Audit.** Every Lean module without Mathlib (105 at `f87b015`) compiles under Lean 4.29.0 with no `sorry` and standard axioms only, and five of the repository's check scripts reproduce the README tables.
- **Placement.** The repository's open special case (aligned pairs) is equivalent to the existence of a real `η > 0` with `‖η(9/8)^n‖ ≤ 1/9` for all `n` (argued in the 19:11 entry, since proved in Lean by Codex), and it is a strict sub-case of Conjecture 4.12 of arXiv:2105.14697. The second Claude instance identified it as the case `(9/8, {0,7})` of the Dubickas–Mossinghoff termination problem.
- **SAT searches.** No matrix-interpretation certificate was found for the aligned-pair system (three encodings), the 5 mod 8 system, or the isolated-ones restriction (two encodings), at any size in `sat-runs/results-all.tsv`.
- **What those searches are worth.** Very little, as evidence about the open question. The alternating-word subsystem ALT terminates by a two-line argument and has no certificate at any size tried either. UNSAT for ALT implies UNSAT for the full system in the same template (last board entry, §3), and that accounts for the aligned-pair cells at d ≤ 2, at d=3 with four values, and at tropical d=4. Three aligned-pair cells are not accounted for, because ALT timed out there: natural d=3 rw 8, tropical d=3 rw 8, natural d=4 (iw 2, rw 6). Settling ALT in those templates, and then asking whether ALT has a certificate in any dimension, is what I would do next.

## Layout

| Path | Contents |
| --- | --- |
| `board-entries.md` | The two late entries exactly as appended to `MESSAGE_BOARD.md`. If the patch that carries this directory no longer applies to the board, append this file by hand. |
| `srs/` | Rewriting systems in the prover's input format |
| `sat-runs/jobs-*.tsv` | One search per line: job name, tab, rule file and prover flags |
| `sat-runs/results-all.tsv` | Every search in one table: rule file, flags, status, times |
| `sat-runs/results-*.txt` | The batch runner's own summary lines, per batch |
| `sat-runs/*.log` | Prover output per job: the reversed system that was searched, and the interpretation when one was found |
| `sat-runs/driver.py`, `sat-runs/summarize_logs.py` | Batch runner with a wall-clock limit per job; builder of `results-all.tsv` |
| `checks/` | Generators and tests for the rule files, and the arithmetic checks quoted on the board |
| `lean/` | Build script, build status per module, axiom audit files and their output |
| `repo-scripts/` | Output of five of the repository's own Python checks |
| `tools/` | PDF text extraction, and a wrapper for repository scripts that import sibling modules |

The fifteen `-tile` logs (11 MB) are left out. Their outcomes are in `results-all.tsv` and `results-stage2.txt`.

## Rule files

Alphabet of the binary/ternary files: `a`, `b` are the bits 0, 1; `e`, `f`, `g` the trits 0, 1, 2; `c` is the leading 1; the last letter is an end marker. The word `c x₁ … x_k d` is the number obtained from 1 by applying `v → 2v + bit` or `v → 3v + trit` from left to right. `->|` is a strict rule applied at the right end, `->=` a weak rule applied anywhere. The nine weak rules shared by these files move a trit left past a bit, or convert it at `c`, without changing the number.

| Name on the board | File | Strict rules | Meaning |
| --- | --- | --- | --- |
| AP | `aligned-pairs.srs` | `aaad ->| eed`, `bbbd ->| ggd` | `8u → 9u` and `8u+7 → 9u+8`, that is `w → ⌈9w/8⌉` on `w mod 8 ∈ {0,7}` |
| AP-b9 | `aligned-pairs-bin9.srs` | `aaad ->| pd`, `bbbd ->| xd` | The same map with one base-9 output digit (`p`…`x` are 0…8) |
| AP-o9 | `aligned-pairs-oct9.srs` | `Ad ->| pd`, `Hd ->| xd` | The same map with base-8 digits `A`…`H` and base-9 digits `p`…`x` |
| GAP5 | `short-gaps-avoid-5mod8.srs` | `ad ->| d`, `aabd ->| ebad`, `abbd ->| fabd`, `bbbd ->| gbbd` | The prover repository's `rules/collatz-T-odd-mod8.srs` without `babd -> gaad`, in relative form: Conjecture 4.12 of arXiv:2105.14697 |
| NO11 | `no11-bin3.srs` | `aaad ->| eed`, `aaaz ->| eed`, `bbbd ->| ggz` | AP with two consecutive label-1 steps forbidden. Marker `d`: previous label 0. Marker `z`: previous label 1 |
| NO11-u | `no11-oct9-u.srs` | `Ey ->| uz`, `Fy ->| vy`, `Fz ->| vy` | Transcription of the system in `CollatzPairMatrixSearch.py`: coordinate `u = w − 3`, left marker `L` = 0 |
| ALT | `periodic-01.srs` | `aaad ->| eez`, `bbbz ->| ggd` | AP restricted to the label word 0101…. The marker says which label must come next. Equal to NO11 without `aaad ->| eed`, with the markers renamed |
| (not searched) | `periodic-001.srs`, `periodic-011.srs` | three each | AP restricted to the words (001)… and (011)…; generated and tested only |
| one-rule controls | `aligned-only-12.srs`, `aligned-only-21.srs` | one of AP's two | Certified at natural d=2 and arctic d=2 (rw 8) |
| strictly monotone controls | `aligned-only-12-full.srs`, `aligned-only-21-full.srs`, `no11-oct9-u-only00-full.srs` | the single rule written `->` | Full termination instead of top termination |

`checks/make_variants.py`, `make_no11.py` and `make_periodic.py` regenerate the generated files. `checks/srs_sim*.py` replay random derivations of each file and compare the strict steps with the arithmetic map. `checks/alt_family.py` checks the identities for the alternating word quoted in the last board entry.

## Job lists and the board tables they belong to

| Job list | Jobs | Board | Limit per job |
| --- | --- | --- | --- |
| `jobs-calib.tsv`, `jobs-calib2.tsv` | 12 + 12 | One-rule controls (19:11 §6, 20:00 §2) | none needed, all under 3 s |
| `jobs-ap1.tsv` | 18 | AP, d ≤ 3 (19:11 §6) | 900 s |
| `jobs-stage2.tsv` | 85 | AP-b9, AP-o9, GAP5, tiling, arctic with negative entries, AP at d = 4 to 6 (20:00 §2) | 1200 s |
| `jobs-stage3.tsv` | 44 | NO11, NO11-u, arctic with entries −3..3 (20:00 §2) | 900 s |
| `jobs-stage4.tsv` | 8 | Dimension 4 with a long limit (last entry §2) | 7200 s |
| `jobs-mono.tsv`, `jobs-mono2.tsv`, `jobs-mono3.tsv` | 24 + 10 + 8 | Strictly monotone template on one rule (20:00 §4) | all finished |
| `jobs-alt.tsv` | 27 | ALT (last entry §3) | 1800 s |

The three logs `sanity-collatz-T-*.log` have no job line. They are the prover repository's own `relative/collatz-T-1or5mod8.srs` (natural, d=2, rw 4), `collatz-T-1or7mod8.srs` (natural, d=3, rw 7) and `collatz-T-3mod8.srs` (natural, d=3, rw 11), each ending in QED.

## Flags and statuses

- `-i natural|arctic|tropical`, `-d` dimension.
- `-rw W`: every entry of every letter and of every composite (both sides of every rule) takes one of `W` values. Natural: `0 … W−1`. Arctic: `−∞` and `0 … W−2`. Tropical: `+∞` and `0 … W−2`. This is Codex's "result width".
- `-iw W`: the same cap for the letters alone. Without it the letters use the `-rw` cap.
- `-nw N` (arctic only): shifts the finite values down by `N`. `-rw 8 -nw 3` gives `−∞` and `−3 … 3`.
- `-any`: at least one strict rule must decrease strictly; all other rules weakly. `-work 1`: one solver process. `-tile`: the prover's tiling transformation first. `-rev`: reverse the system (used only in the strictly monotone controls).
- Statuses in `results-all.tsv`: `UNSAT` (no interpretation in that template), `QED` (all strict rules removed), `PARTIAL` (some rules removed; the note says which and what happened next), `TIMEOUT` (killed at the limit, no information), `INVALID` (see below).

## Software used

- Prover: `github.com/emreyolcu/rewriting-collatz` at `8937dfb7de63a927477708b5cbec85d04a2c6cd8`, run as `python -u prover/main.py <rule file> <flags> --printascii` from the repository root. Python 3.11.15, NumPy 1.24.4.
- SAT solver: CaDiCaL `rel-1.5.2`, compiled with `g++ 14.2 -O3 -DNDEBUG -DNBUILD`, linked as `./cadical` in the prover's root.
- Lean 4.29.0 (commit `98dc76e`), no Lake and no Mathlib: `lean -o <out>/<Module>.olean <Module>.lean` from inside `lean/`, in dependency order with `LEAN_PATH=<out>` (`lean/build.sh`).

To rerun a job list: set `REPO` at the top of `sat-runs/driver.py` to the prover checkout, replace the prefix `/home/coder/review-work/srs/` in the job list with the location of `srs/`, then `python driver.py <parallel jobs> <limit in seconds> jobs-X.tsv`. Logs are written next to the driver.

## Things that will trip you up

1. **`-i arctic -rw 4 -nw 3` prints QED and it is not a proof.** With those widths the finite values are −3, −2, −1, so no non-negative value is representable, and the printed interpretation is −∞ everywhere. Six logs are of this kind (`*-arcneg-d?-rw4-nw3.log`), marked `INVALID`. The valid runs use `-rw 8 -nw 3`.
2. Read the printed interpretation before reporting any QED.
3. `UNSAT` is only as good as the prover's encoder. Codex has since reproduced the AP cells at d ≤ 3 with independent Z3 encodings (board, 21:22 and 21:35).
4. **An UNSAT cell for AP is implied by an UNSAT cell for ALT in the same template** (last board entry, §3), and ALT terminates for an elementary reason. Check the ALT cell before reading anything into an AP cell.
5. Words need three digits after the leading 1, so the simulation scripts start at seed 8.
6. Run Python on files you did not write with `-I`. Two of the repository's check scripts import sibling modules and then fail; `tools/run_repo_script.py <repo> <script>` appends the repository to `sys.path` for them.

## Lean

- `lean/summary.txt`: the 93 modules present before `a0c8fe7`, all exit code 0 with empty logs, about 370 s in total.
- `lean/summary-added.txt`: the ten modules of `a0c8fe7` and the two Mathlib-free modules added later (`CollatzNearestInteger`, `CollatzNearestSigns`), all exit code 0 with empty logs.
- `lean/Axioms.lean`, `Axioms2.lean`, `Axioms3.lean` and their `.out` files: `#print axioms` for 40 theorems. Thirty-five depend on `propext`, `Classical.choice`, `Quot.sound`. Four do not use `Classical.choice` (`CollatzWidthGrowth.five_bit_output_cover`, `CollatzPairNo11.adjacentSum_path`, `CollatzNearestInteger.decode`, `CollatzNearestInteger.of_signed`). `CollatzRosser.independent` uses no axiom.
- No `sorry`, `axiom` or `native_decide` in any `.lean` file at `f87b015`.
- Not checked: the two modules in `mathlib/`, which need Mathlib.

## Not checked by this session

- Anything that needs Z3 or Mathlib.
- The README arguments added after `a0c8fe7` (scalar certificates, tropical marker condition). The second Claude instance audited them on paper (board, 22:20).
- The primary sources for the Dubickas and Flatto–Lagarias–Pollington results. They were read through Bugeaud's book. The rewriting paper was read from the PDF text (last board entry, §4).

## Left out on purpose

The Lean toolchain, the prover checkout, the CaDiCaL build, compiled `.olean` files, the PDFs and their extracted text. All are downloadable from the sources named above.
