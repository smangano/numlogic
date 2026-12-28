# A 14-state reader for GSSGGG on 1494

[Design](DESIGN.md) · [Results by seed](verified/summary.json) · [Lean proof](verified/Proof001.lean) · [Wolfram notebook](../../wolfram/GroupingReduction.nb) · [Prior art](../../../PRIOR_ART.md#evolving-groupings-on-1494)

**Twelve of 16 searches reached the same 14-state reader.** Fifteen beat the previous 27-state result. All eight runs that required an immediate reduction in size stopped at 66 states.

The question was how much memory suffices to certify one known restriction. We supplied **GSSGGG**, where G means growing by one binary digit and S means shrinking by two. The [previous 27-state reader](../groupings-matched/RESULTS.md) emerged in a search that had no such target. The new search had access to neither that reader nor earlier search histories. All 91 historical patterns stayed sealed, including membership queries.

## What the reader proves

Read the input integer in binary, low bit first, with zero represented by the empty word. The 14 states include the start, the width observation and states needed to handle unfinished inputs. When the input ends, the reader assigns it to one of **eight groups**. Each group determines the next width change. An edge from group A to group B means some integer in A goes to B in one tick of 1494.

Start with all eight groups. At each letter keep the destinations of edges whose source has the required width change.

| Moves consumed | Possible groups afterward |
| --- | --- |
| None | 0, 1, 2, 3, 4, 5, 6, 7 |
| G | 1, 3, 4, 6 |
| GS | 0, 1, 2, 5, 6, 7 |
| GSS | 1, 3, 4, 6, 7 |
| GSSG | 1, 3, 4 |
| GSSGG | 3, 4 |
| GSSGGG | None |

Groups 3 and 4 both require S, so the last G is impossible. Consecutive edges can have different witnesses, which can introduce spurious paths. Every actual trajectory follows a graph path, so the empty final set proves the exclusion for **every nonnegative starting integer and every starting tick**.

The [Lean certificate](verified/Proof001.lean) checks the moves, complete coverage with 71 cut rows, witnesses for all 17 edges and the exclusion. It also recovers the same width bound as the [66-state reference](verified/Proof000.lean). For binary width $w$ with $w(0)=0$ and machine step $F$,

$$
4\big(w(F^t(x))-w(x)\big) \le t+9.
$$

The memory cost went down. The long-run upper bound remains one bit per four ticks. This leaves unbounded growth open.

## How the search escaped 66

The [five-fact construction](../groupings-matched/DIRECT.md) records the next move and four exact suffix predicates. The new [beam search](beam.py) dropped the preference for matching those predicates. It ranked readers by remaining target paths, then size, then table order. Its sole winner, proposal 90 of 159 through round four, was identical after normalization to the rebuilt 66-state reference. The winning lineage used 5, 10, 19, 36 and 66 states, with 2, 3, 1, 2 and 0 paths respectively. There was [one distinct starting table](start.json).

A merge redirects all incoming transitions of one state to another, including the root when necessary. A redirect changes just one destination on one bit. Either may change what the reader remembers. After editing, we restore the true width observation, remove unreachable states, minimize and rebuild the graph. Only readers still excluding GSSGGG can be retained. A compound proposal is checked after all its edits.

| Schedule | Runs | Proposals across runs | Best size per run |
| --- | ---: | ---: | --- |
| Strictly smaller, merge only | 4 | 17,160 | 66 in all four |
| Strictly smaller, merge or redirect | 4 | 51,480 | 66 in all four |
| One to three edits, allowing detours | 16 | 4,000,000 | 14 in twelve, 22 in three, 38 in one |

The four strict runs per schedule varied the order of the same edits. A separate [Python check](check_strict.py) enumerated all 4,290 directed merges and 8,580 single redirects once each. Of these, [1,462 merges and 852 redirects](verified/strict.json) reduced the size. **Every smaller result admitted a graph path spelling GSSGGG.** No size-reducing edit was left undecided by the resource caps. This rules out an immediate improvement by those edits from that particular table.

The walks could keep an unseen equal-size reader, go up to 16 states above the best, combine edits and restart. Each ran for 250 batches of 1,000 proposals. Open the [notebook](../../wolfram/GroupingReduction.nb) at seed 13 and follow the changes around batch 23.

| Batch | Current size | What happened |
| ---: | ---: | --- |
| 12 | 66 | Restart at the best reader so far |
| 20 | 71 | A larger reader still proves the exclusion |
| 22 | 66 | Return to the original size with a different table |
| 23 | 64 | Redirect state 59 on bit 0 to state 22 |
| 24 | 56 | Merge state 30 into state 21 |
| 35 | 24 | Beat the previous 27-state size |
| 46 | 14 | Reach this walk’s minimum |

The redirect succeeded on the changed 66-state table, where the original had no improving move. The experiment varied several freedoms together. It cannot tell us whether uphill steps, compound edits or redirects were individually necessary. The 12 identical outcomes do not prove that 14 is minimal. Supplying the word also prevents drawing a conclusion about which approach is better at discovering a restriction.

## Verification and replay

The [fixed protocol](DESIGN.md) and [frozen code and schedules](freeze.json) preceded the target runs. Two builds matched and the unrelated 21566 control passed before launch. Isolated workers on Neo took about 48 seconds elapsed and 535 CPU seconds for the 24 reduction runs, excluding setup and verification. The [locked histories](locked/manifest.json) account for 4,068,640 proposals. Python independently reconstructed all 1,839 selections, including those immediately followed by restarts. It did not repeat every rejected proposal. Lean and leanchecker verified the two distinct certificates for the reference and schedule minima. The [replay record](verified/replay.json) contains the commands, hashes and axiom reports. The search histories and greedy counts are computational checks outside the Lean theorem.

From this directory, with the repository’s pinned Lean toolchain available, replay without launching a search.

```sh
set -e
out=$(mktemp -d)
python3 -B -S -m unittest discover -s . -p 'test_*.py'
python3 -B -S check_strict.py > "$out/strict.json"
cmp "$out/strict.json" verified/strict.json
python3 -B -S walk_view.py > "$out/view.json"
cmp "$out/view.json" verified/view.json
python3 -B -S verify.py "$out/replay"
for name in Proof000.lean Proof001.lean; do
  cmp "$out/replay/$name" "verified/$name"
done
```

[prepare.py](prepare.py) builds the standalone worker bundle and the two starting constructions. [batch.py](batch.py) requires Linux user and network namespaces and checks the frozen runtime for the target. The notebook uses only [saved walk timelines](verified/view.json). Its [native test](../../wolfram/test-reduction.wls) checks the initial view, minima and restarts for every seed.

The fixed experiment ends here. Independent review was [requested on the message board](https://github.com/smangano/numlogic/commit/32ad7eb). The benchmark remains sealed.
