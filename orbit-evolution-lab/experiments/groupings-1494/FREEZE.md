# 1494 grouping pilot · pre-run commitments

28 December 2026 · [protocol](PROTOCOL.md) · [independent critique](https://github.com/smangano/numlogic/blob/6072f47/MESSAGE_BOARD.md#L24098) · [control checks](VALIDATION.md) · [file digests](freeze.json)

Sal authorized the pilot after merging #118. Only the public criteria in §§1–4 apply. The benchmark stays sealed even if a finalist qualifies for a later review. A separate custodian verified the pinned fixture offline and committed [its digest](custody/SHA256). The custody directory is excluded from all workers. No one-bit query, SAT calibration, tuning or additional run.

## Commitments

- Use scanner code 1494. Reconstruct its six rows by successive division by six, compute the width change from the final transition and flush, and check the empty and one-bit inputs. Require the minimized fixed observation to have five states. Reject unsupported moves. Every method starts with this observation.
- Use the published 16, 32, 64 total-state caps in one run, 4,096 cut keys, 16,384 states per intermediate automaton, 512 attempts and 120 worker CPU seconds per arm and seed. All overflows and duplicate proposals cost an attempt. Uniform future stops on a repeat or an unaffordable next step. Directed refinement stops at exhaustion or its shared budget. A timeout invalidates a comparison. Search CPU runs from setup through final ranking. Output serialization and transfer are outside the search clock. No auxiliary search.
- Uniform and beam run once. For each seed 0 through 7 run random, neutral and evolution. The seed for Python 3.12.3 Random is the big-endian integer SHA-256 of ASCII `oel-groupings-v1/{seed}/{stream}` with stream `fresh`, `parent` or `edit`. Use row-major successors then labels. The first proposal is constant. Proposals 2–16 are coupled across all three methods. After that, both inherited arms draw fresh on 24, 32, …, 512. Draw an edit uniformly in the order in [grouping_edits.py](../../oel/grouping_edits.py), choose parents with replacement in insertion order, then operands. For cloning choose an eligible state, an incoming edge, the outgoing bit and a new target. A preimage split chooses among edges with a branching source. A relabel first flips a fair coin, even if one direction is impossible.
- Use low-first, zero-before-one breadth-first enumeration. Resolve score ties by the unsigned byte order of compact sorted-key JSON of the normalized reader (label, moves, step). Distinguish all missing move sets of lengths 1–5 by a binary heap bit mask. Score all words through length 8. In §4 compare every evolved champion against the joint intersection of all 18 control champions in its band, then check its first witness against **every** affordable control ever admitted. Reverse direction compares the strongest direct reader with that evolved champion. Include both directions of the comparison in replay. Leave unresolved products unresolved.
- Spend at most 1,800 CPU seconds on the second-export prefix check, finite verification and Lean together. Check admissions, all graphs and archived witnesses, regenerate each distinct finalist, and deduplicate identical proof submissions. No replacement if verification fails. Save exact cut rows, potentials, cycles, witnesses, attempts, distinctions, lineage and winner IDs. SHA-256 of the normalized partition identifies the reader. Run digests cover uncompressed canonical JSON including clocks. For comparison across reruns, use identities, attempts and proof hashes rather than the clock-dependent digests.

## Isolation and rehearsal

The launcher packages reviewed text by explicit file name in memory, strips the example wrapper and takes only the exception class from the earlier product code. The pinned local Docker image supplies Python. It runs unprivileged with a read-only filesystem, no host mounts, no network, no added capabilities, no site packages and no import path from the repository. A Python audit hook records late imports and stops on file opens, OS access, networking, subprocess or native library access after standard modules load. No benchmark data is in the payload. The second packaging has a decoy file outside the allowlist. Independently regenerate the first 32 proposals of all 26 runs (or the shorter deterministic exhaustion) and require identical logs. A partial packet file preserves output on interruption.

On unrelated scanner 21566 the 40-attempt rehearsal reproduced all prefixes and all 78 winner IDs across two launches. Nine distinct finalists passed Lean compilation and kernel replay. Run from this directory, with a new directory for each output.

~~~sh
python3 -B -S pilot.py control /tmp/oel-control
python3 -B -S compare.py /tmp/oel-control /tmp/oel-check --control
~~~

For the registered pilot, commit the output of `python3 -B -S pilot.py freeze` before `python3 -B -S pilot.py launch locked`. Commit the lock before `python3 -B -S compare.py locked verified`. The search must run with the pinned local image. Leave any comparison against the historical exclusions to a separate future decision.
