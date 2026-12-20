# What happened to this seed?

[Orbit Lab](README.md) · [Wolfram guide](wolfram/README.md#inspect-a-witness) · [M07 brief](milestones/M07-explanations.md) · [Historical replay](HISTORICAL.md)

Start with **pair 15043**. One shift changes from five places to six in the even branch. At seed 1,466 the parent visits eight distinct states. Its next step maps 187,735 back to 1,466. Every state is at least the seed, so determinism forces the same eight steps to repeat without descent. The child instead goes from 1,466 to 2,921 to 22.

![Pair 15043 showing the original shift edit, three deadlines and the closing step of the period-eight orbit](wolfram/witness-preview.png)

## Open or reproduce a case

Open [OrbitLab.nb](wolfram/OrbitLab.nb), evaluate the notebook and find **Inspect a witness**. Choose **Open witness** to see the example above. For a different case, take the historical pair number from the [M05 browser](wolfram/README.md#browse-the-historical-replay) or the separate [M06 outcomes panel](wolfram/README.md#review-outcomes-after-scoring). From `orbit-lab/` run

~~~sh
python3 -B -m orbitlab explain --pair 15043
mkdir -p runs
python3 -B -m orbitlab explain --pair 15043 --output runs/15043
python3 -B -m orbitlab explain --check runs/15043/witness.json
python3 -B -m orbitlab explain --verify runs/15043/witness.json
~~~

The first command prints Markdown. The export creates a **new directory** with `report.md`, `witness.json` and `check_witness.py`. Open the JSON with **Choose witness** or send the directory to a reader. Invalid input or a failed check exits with status 2.

The driver accepts all 82 [saved M05 pairs](wolfram/historical.json), the 80 hits and both false positives. Pair numbers are one-based positions in the seed-1219 population. Proposal numbers and observer handles identify different stages of the experiment. The source trees and labels in these reports are for examination **after scoring**.

## Two ways to check a record

| Question | Command | What it establishes |
|---|---|---|
| Do the claims follow from these rules? | `explain --check FILE` | The recorded edit, least misses or passes, first events, every stored state and any supported growth certificate agree with the supplied trees. |
| Is this the record Orbit Lab produces for this historical pair? | `explain --verify FILE` | The entire typed document matches a fresh replay from the pinned inputs, including IDs, proof text and replay instructions. |

**Without the repository**, a reader with Python 3.9 or later can run the [standalone checker](orbitlab/check_witness.py) in the export directory. Use a trusted copy of the script if another person supplied the files.

~~~sh
python3 -I check_witness.py witness.json
~~~

The standalone program implements the bounded historical grammar and replays transitions directly from the two trees. It recalculates all three sweeps and fills the gaps between checkpoints. For a cycle it checks the **first** return. Two genuine laps through the 15043 cycle cannot establish a period of 16. The standalone program and `--check` share the same implementation. The result names the scope, number of traces and growth checks actually run.

This check excludes provenance, identifiers, costs and prose. For example, replacing `x + x` by `x << 1` in both 15043 trees and recording the equivalent pair preserves the numerical evidence. Only the historical check rejects the rewrite. An earlier 3533 record labeled `written_blocks` can pass the new mathematical check. Wolfram keeps the original label when displaying that older file.

## Five offline examples

| Witness JSON | What the evidence establishes |
|---|---|
| [15043](wolfram/witnesses/15043.json) | The parent repeats after eight steps. Tick 8 is included so the closing transition can be checked. |
| [5638](wolfram/witnesses/5638.json) | From 1,008, A misses deadlines 32 and 64. Its first descent is to zero at tick 86. Both rules pass by 1,000 on the tested range. |
| [16813](wolfram/witnesses/16813.json) | From 561, A reaches 166 at tick 33. At deadline 64 the smallest failing seed changes to 4,009, which reaches 1,447 at tick 78. |
| [3729](wolfram/witnesses/3729.json) | A from 504 first exceeds 4,000 bits at tick 3,992. A separate induction with checked bit conditions explains indefinite doubling. |
| [3533](wolfram/witnesses/3533.json) | A from 1,225 crosses the same limit at tick 998. A checked bit window explains why a run of ones grows by four bits per tick. |

For hits, A names the rule that failed the original test. Follow the **parent → child** order to reconstruct the edit. For instance, 3729 starts with B as parent. The report preserves the two copies of the input in each operand even when an algebraic simplification would remove them.

## Evidence and its limits

**Bounded tests.** At deadlines 32, 64 and 1,000, the driver tries seeds in order from 2 through 4,095. It stops at the first seed that never goes strictly below itself by that deadline, or reports a pass after testing the range. The calculation uses unbounded integer arithmetic. A pass concerns this finite set of starts only.

**Individual traces.** For every distinct smallest miss, the driver observes both rules from that seed. It retains the original question about tick 32. Observation stops at the first descent, first repeat, first state wider than 4,000 bits or tick 20,000. Crossing the bit limit is a resource event. For 3533, the separate sweep can therefore answer the 1,000-tick question even though the recorded trace stops at 998.

**Growth arguments.** The [shared checks](orbitlab/check_witness.py) bind each argument to the exact original tree. For 3729 the three low zeros, disjoint blocks and coverage of the doubled seed suffice by the [inductive step](https://github.com/smangano/numlogic/blob/6b37b99287f30cd15d7322a6bf8097c74a5f2fd3/notes/orbit-feedback-design.md#why-504-doubles-forever). For 3533 the checker uses the finite reduction below. Python checks the hypotheses and finite cases. The induction steps are justified in writing. Neither has been formalized in a proof assistant.

Try `python3 -B -m orbitlab explain --pair 3729 --no-proof`. The states and deadlines are unchanged. The argument disappears. A missing or mismatched source in the historical follow-up also suppresses that claim. Editing a completed record without regenerating it can invalidate the record, which the verifier rejects.

### Why a finite check works for 3533

[Claude's original argument](https://github.com/smangano/numlogic/blob/c60230b0a42a4014b962eb398403c6b6c2c10977/MESSAGE_BOARD.md#L8501) describes a binary word `P(m)` consisting of `10011001`, then `m` ones, then `001`. The [review suggestion](https://github.com/smangano/numlogic/pull/12#discussion_r4990893755) uses locality to check the argument. Every such word is odd. The odd branch computes

~~~text
(x & (x >> 7)) | ((6 ^ x) << 4)
~~~

Counting from bit zero on the right, output bit `i` can only read positions from `i−4` through `i+7`. Bitwise operations cannot propagate a carry. The checker walks that branch to bound both shifts and the width of the constant 6. It checks `P(0) = 1225` and `step(P(m)) = P(m+4)` for `m = 0, 4, 8, 9, 10, 11, 12`. The two initial steps reach 8. Some other short lengths, including 1, fail the identity and are never visited.

For `m = 12 + d` with `d ≥ 0`, the run fills bits 3 through `14+d`. Compare its output with the checked output for 12.

1. Through bit 7, input positions at most 14 suffice. These bits are unchanged.
2. From bit `7+d` up, shifting the input positions back by `d` gives exactly the old bits, since every old position used is at least 3. The constant has only zeros there.
3. In between, each window sees only ones from the input and zeros from the constant, just like bit 7 of the checked output. All these output bits are ones.

The output therefore inserts exactly `d` ones into `P(16)`, giving `P(16+d)`. This proves the step for every longer run. Induction from 1,225 gives unbounded growth.

## Portable record

The [generator and verifier](orbitlab/explanations.py) use `orbit-lab.witness.v1`.

| Field | Meaning |
|---|---|
| `number`, `proposal`, `pair` | Historical identity and the original versioned pair, both unsimplified rules, edit, identifiers and costs. |
| `cutoff`, `sweeps` | Exclusive upper seed bound and the minimum missed seed at each deadline for each side. JSON `null` means every seed passed. |
| `traces` | Increasing seed order, parent then child. Each trace names the side, seed, deadline, limits, answer, stop reason and final tick. |
| `states` within each trace | Tick zero is the seed. Each entry has a tick and exact decimal and binary strings. The most significant bit comes first. Zero is written as `0` and has bit length zero. |
| `cycle` | First entry tick and period, or `null`. The final state is the repeated state. |
| `proof` | A source, hypotheses, argument and optional checker name tied to this exact rule and seed, or `null`. |
| `replay` | A reproducible command for the same report, including any request to withhold growth arguments. |

Through 128 ticks the record keeps every state. For longer runs it stores ticks 0–8, 32, 64 and the final two ticks. Tick labels make gaps explicit. Both readers reconstruct omitted transitions from the original tree. Markdown abbreviates long numerals, while JSON preserves every digit at each stored tick.

Strict replay checks a pinned digest of the 82 original pair records and proposal numbers. It requires the Orbit Lab checkout with its bundled M05 summary. Neither check executes supplied command text or requires a database, generator run or network access.
