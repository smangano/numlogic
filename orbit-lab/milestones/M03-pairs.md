# M03 · Generate and compare neighboring rules

[Roadmap](../ROADMAP.md) · Requires [M02](M02-outcomes.md)

**User story.** Show me a one-operator edit and the smallest starting value that changes the answer to a finite descent question.

Define a versioned generator configuration with the primitive set, grammar depth, literal and shift ranges, selection weights, allowed edits and random seed. Keep random streams for edits and observation samples separate. Record the original parent, edit path, old and new subtrees, child, and family identity before any simplification. Count original operation and literal costs. Keep unordered pair identity separate from edit direction.

Build a comparison command for supplied pairs as well as generated ones. Evaluate each rule on all starts from 2 up to the exclusive cutoff. A concrete failure settles that rule’s universal test. A pass requires complete coverage. Preserve unknowns and distinguish the earliest observed failure from a verified minimum if any earlier start is unresolved.

Keep the [M02 evidence](M02-outcomes.md#handoff-2026-12-19) for each miss and unknown, including in hit records. Use the [original paired fixtures](../CONTROLS.md#original-paired-rules) as controls. A and B identify the historical outcomes and must never be used to infer parentage or predict the answer.

## Acceptance

- [x] Replay an edit and recover the exact child. Reversing a pair preserves its unordered identity. Changing observation seeds leaves generation unchanged.
- [x] Both rules in pair 3729 pass at eight bits, exactly one fails at nine bits, and 504 is the minimum failing seed. Its bit length is nine. Show the differing operator.
- [x] Report both-fail, both-pass, one-pass and inconclusive cases. A single unresolved rule never produces a confirmed hit.
- [x] Verify that misses retain their `stop_reason` and `witness`. Distinguish a late descent (5638 A), a cycle (15043 A), a completed horizon and a late bit cutoff (3729 A). Preserve a null witness for the latter two.
- [x] For pair 16813 the seed 561 descends at 33 while the 64-step all-seed test through 4,095 still fails. Save the other witness.
- [x] The two [three-shift controls](../../notes/orbit-feedback-design.md#a-control-that-defeats-every-small-orbit-classifier) agree on every history below 8 and receive opposite larger-cutoff labels.
- [x] Compare both 3729 traces in the notebook with a shared tick and bit window. Mark missing states explicitly when the traces have unequal lengths.

**Stop here.** Deliver the local demo and fixtures. Leave broad population searches and ranking to later milestones.

## Handoff 2026-12-19

**Complete.** Verified [391348a](https://github.com/smangano/numlogic/commit/391348a) in a fresh checkout on macOS ARM64. Start with [the comparison command](../README.md#compare-neighboring-rules), [generator configuration](../configs/README.md) and [Wolfram comparison panel](../wolfram/README.md#compare-neighboring-rules).

Run from `orbit-lab/` with the supplied examples and configuration.

~~~sh
python3 -B -m unittest discover -s tests
/usr/bin/python3 -B -m unittest discover -s tests
python3 -B -m orbitlab compare examples/3729-a.json examples/3729-b.json --small-cutoff 256 --cutoff 512 --deadline 32
python3 -B -m orbitlab compare examples/16813.json examples/16813-b.json --small-cutoff 256 --cutoff 4096 --deadline 64 --horizon 96 --focus-seed 561
python3 -B -m orbitlab compare --generate configs/demo.json --index 0 --cutoff 16 --deadline 32
kernel=/Applications/Wolfram.app/Contents/MacOS/WolframKernel
"$kernel" -noinit -noprompt -script wolfram/build.wls
"$kernel" -noinit -noprompt -script wolfram/test-analysis.wls
"$kernel" -noinit -noprompt -script wolfram/test.wls --driver --frontend
git diff --exit-code --stat
~~~

| Check | Observed result |
|---|---|
| 3729 A → B | XOR becomes addition at `expr[1][2][0]`. Both pass below 256. Below 512 A passes 509 of 510 and B passes all 510. The only miss is 504, nine bits. |
| 16813 A → B | The focused seed 561 passes at 33. A misses at 4,009, 4,011, 4,013 and 4,015. The [minimum witness](../tests/fixtures/16813-at-64.json) reaches 1,447 at tick 78. B passes all 4,094 starts. |
| Generated pair 0 | Both fail first at 4. The edit at `[1,1,0]` changes addition to XOR. |
| [Other controls](../tests/test_controls.py) | Reports retain the late descent at 86 for 5638 and the period-eight return for 15043. In 3729 a completed horizon at tick 32 and a 41-bit cutoff at tick 33 both retain a null witness. |
| [Three shifts](../CONTROLS.md#three-shifts) | The two pairs agree below 8. Only the second pair is a hit below 16. |

Python 3.15.2 and 3.9.6 each passed 65 tests. Wolfram 15.0.1 passed 59 integrated checks and rebuilt the notebook without a diff. In a separate copy of only `wolfram/`, `"$kernel" -noinit -noprompt -script test.wls` passed 28 standalone checks. The analysis validator also passed with Mathics3 10.0.1 using `mathics -q -f wolfram/test-analysis.wls`. Saved button actions ran programmatically and the front end rendered the [comparison](../wolfram/comparison-preview.png). Live clicks and system dialogs were outside these checks.

**Decisions for replay.** File order sets edit direction. The [pair record](../orbitlab/pairs.py) preserves both trees, shared edit context and costs. The generator reserves an editable path, which biases its draws. Keep the original trees for replay. The separate historical generator remains the reference for M05. The [sweep](../orbitlab/comparison.py) retains summaries for every miss and unknown plus both focused prefixes. Memory and output size can grow with the number of unresolved or failing starts. No acceptance failures remain.

**Next eligible milestone** is [M04](M04-replay.md). This demo compares one pair at a time. It does not store runs, search populations or train a scorer.

### PR 6 review follow-up

[823713f](https://github.com/smangano/numlogic/commit/823713f) addresses the [three review comments](https://github.com/smangano/numlogic/pull/6). Comparison now checks the requested horizon against the step budget before any rule evaluation. The [one-step agreement fields](../README.md#one-step-agreement) are available in Python and Wolfram. Keep them outside blind observer inputs. Pair 3729 first gives different outputs at 3, while its first deadline miss remains 504.

Full evidence remains the default. The [optional summary](../README.md#limit-the-evidence-in-a-report) retains the first N entries of each evidence list, with exact totals and the same focus and decisions. Use the full format for a complete event archive. Comparing `x + 0` with `x + 1` at `--cutoff 65538 --deadline 32` gave 65,536 misses per side. Adding `--evidence-limit 3` reduced the output from about 33 MB to 3.6 KB.

Rerunning the checks above on a fresh copy passed 70 tests per Python version, 60 integrated Wolfram checks and 28 standalone checks. The notebook and saved trace rebuilt byte for byte. The analysis validator passed under Wolfram and Mathics3.
