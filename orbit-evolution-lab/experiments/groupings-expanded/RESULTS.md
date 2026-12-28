# One more restriction at 64 states on machine 1494

[Design](DESIGN.md) · [Frozen implementation](https://github.com/smangano/numlogic/commit/7483bba) · [Locked runs](locked/manifest.json) · [Paired results](stats.json) · [Lean proof](verified/Proof013.lean) · [Wolfram viewer](../../wolfram/ExpandedGrouping.nb)

**Changing what the archive preserved made a difference.** The structural archive found a 29-state grouping that rules out a sequence of six width changes. Every one of the 108,167 distinct readers found by the four control methods at or below 64 states leaves that sequence possible. With more memory both direct methods also rule it out. No method improved the earlier growth rate of 1/4.

This was a single development comparison on a familiar machine. We did not query the 91 historical patterns, even indirectly through a pass/fail test. The exclusion came from comparing the frozen finalists to one another. All 25 distinct certificates passed kernel replay. Independent review is pending.

## What the grouping proves

Write G for gaining one binary digit and S for losing two. For every nonnegative integer and every starting tick, **GSSGGG is impossible**. The 29-state reader places each input in one of 13 groups. It reads the bits once, low bit first. Draw an arrow between groups whenever some input makes that transition in one tick. The proof checks coverage of all inputs and supplies a concrete example for each arrow.

Follow every possible starting group through the graph. At each step keep only the groups with the requested move, follow their outgoing arrows and remove duplicates. The numbers below count possible groups after each prefix. They can increase because a group can have several successors.

| Method | States | Start | G | GS | GSS | GSSG | GSSGG | GSSGGG |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Structural archive, seed 2 | 29 | 13 | 5 | 7 | 11 | 4 | 3 | **0** |
| Directed, cap 64 | 19 | 6 | 3 | 5 | 6 | 3 | 2 | 1 |
| Uniform, cap 64 | 26 | 12 | 7 | 8 | 11 | 7 | 5 | 3 |
| Directed, cap 128 | 120 | 32 | 20 | 21 | 28 | 15 | 8 | **0** |
| Uniform, cap 128 | 94 | 34 | 21 | 23 | 30 | 18 | 9 | **0** |

Zero makes a path impossible on the real machine. A positive count is inconclusive because consecutive arrows can require different integers. The [independent path check](verified/paths.json) reconstructed one abstract path per distinct eligible control reader, including readers that lost. It checked all 649,002 individual edges against actual integer ticks. This comparison covers uniform refinement, directed refinement, fresh random proposals and neutral inheritance. It is a statement about the readers those searches found. A different direct construction with 29 or fewer states might do just as well.

[Proof013](verified/Proof013.lean) proves the exclusion as `excludes0`. It also proves the same bound as the [pilot](../groupings-1494/RESULTS.md). If $w$ is binary width with $w(0)=0$, then

$$
4\bigl(w(F^t(x))-w(x)\bigr) \le t+9.
$$

The orbit $2\to7\to14\to29$ gains three bits in three ticks. At this slope the constant 9 is sharp. We have no proof that the slope is optimal. Removing a path from a graph can leave the fastest cycle in that graph unchanged. Such a cycle need not occur in an actual orbit.

## How the methods compared

Each entry counts runs that reached 1/4 with a reader at or below that cap. The deterministic methods ran once each. All other runs used paired seeds 0 through 7. No candidate scored below 1/4, including the diagnostic up to 1,024 states. A miss in this table had rate 1.

| Method | 64 | 128 | 256 | First hit at 64, in seed order |
|---|---:|---:|---:|---|
| Structural archive | 8/8 | 8/8 | 8/8 | 1985, 1031, 3003, 826, 1297, 6605, 1429, 3531 |
| Original archive key | 0/8 | 0/8 | 0/8 | None |
| Neutral inheritance | 7/8 | 8/8 | 8/8 | 6581, 1098, 16065, 18437, 4874, 155, —, 2618 |
| Fresh random | 0/8 | 0/8 | 0/8 | None |
| Uniform refinement | 1/1 | 1/1 | 1/1 | 3 |
| Directed refinement | 1/1 | 1/1 | 1/1 | 10 |

The structural archive beat neutral inheritance on the rate once at 64, and tied it in all other paired comparisons at these caps. Both direct methods recovered the rate much earlier. [All paired counts and lineages](stats.json) include the intercept $K$ in the bound on width gain $\rho t+K$, and $A$, the number of allowed nonempty G/S sequences through length eight. At rate 1/4 the finalists have $K=9/4$. At rate 1 they have $K=0$.

The structural search for seed 2 first reached the rate goal at attempt 3,003. At attempt **14,281** the search obtained the 29-state reader. Its graph allows 313 short sequences against 324 for each direct winner at cap 64. Comparing arbitrary finite G/S sequences by product search established strict inclusion in the best direct reader's language at that cap. The forward search found GSSGGG after 12 product tuples. The reverse search exhausted 10 tuples. This was the only one of [48 archive comparisons](verified/comparison.json) to produce an exclusion shared by none of the controls. At 128 and 256 states both direct winners also exclude GSSGGG.

## What changed inside the search

Both archives retain the highest ranked reader per cell and draw parents from occupied cells. The original key records exactly which short G/S sequences are missing through length five. The structural key counts the groups observed per move and the size of the largest group on inputs 0–255. Both include a memory band. The new bands end at 64, 128, 256 and 1,024, so differences from the pilot cannot be attributed solely to a longer run.

| Archive | Occupied cells per run | Distinct parents per run | Distinct children admitted from joins, all seeds |
|---|---:|---:|---:|
| Original | 1 | 1 | 0 of 27,936 |
| Structural | 5,095–5,945 | 5,535–6,067 | 5,669 of 28,017 |

Every reader in the original archive fit in the first band and allowed all 510 G/S sequences through length eight. The base reader kept the sole cell. Reclassifying the very same readers by the structural key yields 110–116 cells per run. These counts explain why the original search kept selecting the same parent. They also make it hard to attribute the gain specifically to selecting for quality. Neutral inheritance draws parents from all admissions and came close on slope.

### The useful intermediate that looked worse

The last three entries in the winning lineage show what a structural distinction bought. Each row descends directly from the one above it. The G, S and zero columns count groups on the 256 inputs used for the descriptor.

| Attempt | Edit | States | Rate | $K$ | $A$ | G | S | Zero | Largest group |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 3,444 | Relabel | 26 | 1/4 | 9/4 | 324 | 5 | 6 | 1 | 63 |
| 5,438 | Redirect an edge | 27 | 1/4 | 9/4 | 324 | 5 | 6 | 1 | 59 |
| 14,281 | Split by preimage | 29 | 1/4 | 9/4 | 313 | 5 | 7 | 1 | 59 |

All three have exactly the same missing sequences through length five. Had the original archive seen 3,444 and then 5,438 in that order, the second would have lost on state count. The structural archive gave 5,438 a separate cell because the largest group shrank from 63 inputs to 59. Its child then reduced the short-sequence count by eleven. The six-move witness was beyond the length used by the original key.

Open the [notebook](../../wolfram/ExpandedGrouping.nb) at seed 2 and cap 64. Expand **Trace the structural winner and its ancestors** to see the full [lineage](verified/graphs.json). The first eight entries in that lineage still allowed all 510 short sequences.

The exceptional reader had 12 entries in its lineage including itself. The lineage started with a fresh reader, followed by splits using preimages, edge redirects and relabelings. Its peak was 29 states and it used **no joins**. This run provides an example of preserving useful distinctions. It gives no evidence that combining two parents was necessary. The wider population could use up to 1,024 states, so the lineage alone does not establish that rerunning with a hard 29-state cap would succeed.

## Reproduction and limits

[Search settings](DESIGN.md) · [Frozen hashes](freeze.json) · [Control code](witness.py) · [First replay](verified/replay.json) · [Completed replay](verified/resume.json) · [Prior work](../../../PRIOR_ART.md#evolving-groupings-on-1494)

- Neo ran 32 stochastic searches and the directed method for 20,000 attempts each. Uniform stopped at attempt 9 when the next refinement exceeded the cut limit. Across the 34 logs there were 660,009 attempts and 276,835 admissions, counting duplicates across runs separately. The search used 185.11 CPU seconds in 12.82 seconds elapsed in parallel, excluding preparation and verification.
- The exports contained the generic machinery and frozen task settings. They used an isolated filesystem and disconnected network. The search implementation matched the Python reference on 1,194 distinct control readers of an unrelated machine before launch. All 34 deterministic prefixes agreed. The [ledgers were locked](https://github.com/smangano/numlogic/commit/517fc83) before the comparisons.
- The independent Python check reconstructs every winning graph and tests the comparisons. The 102 reported slots reduce to 25 distinct Lean submissions. The 1,024-state summaries are diagnostic only. No Lean claim covers the completeness of the search or the losing readers.

**Verification completed in two passes.** Lean 4.29.0 and `leanchecker` checked 21 certificates before the first run hit Lean’s recursion and heartbeat limits while compiling Proof021 (3,953 rows). The original [comparison](verified/comparison.json) and [first replay](verified/replay.json) retain that failure and their initial incomplete status. [The continuation](resume.py) verified the same source hashes and toolchain, rebuilt the dependencies and finished the four outstanding modules with `-DmaxRecDepth=16384 -DmaxHeartbeats=10000000`. No search, certificate or theorem changed. The [combined result](verified/resume.json) qualifies only `structure-2-64` for review. The two Lean passes used 459.07 and 439.58 CPU seconds, 898.65 of 1,800 in total. The checked theorem dependencies were `propext` and `Quot.sound`.

For a quick check, run `python3 -B -S -m unittest discover -s . -p 'test_*.py'` here. This checks the saved records, regenerates the exceptional certificate from its ledger and tests the fast routines on controls. The GitHub workflow compiles that certificate separately.

From this directory, with the repository's Lean toolchain on the path, reproduce the post-lock checks without running another search. The first command needs a new directory. The original checker can encounter Lean’s elaboration limits on Proof021. In that specific case the second command resumes the unfinished modules using the remaining portion of the same 1,800 CPU seconds. It checks the original hashes and refuses other failures. The last two Python scripts use the saved comparison in `verified/`.

```sh
python3 -B -S check.py locked NEW_OUTPUT || python3 -B -S resume.py NEW_OUTPUT
python3 -B -S stats.py locked NEW_OUTPUT/stats.json
python3 -B -S witness.py > NEW_OUTPUT/paths.json
python3 -B -S view.py > NEW_OUTPUT/graphs.json
cmp stats.json NEW_OUTPUT/stats.json
cmp verified/paths.json NEW_OUTPUT/paths.json
cmp verified/graphs.json NEW_OUTPUT/graphs.json
wolframscript -file ../../wolfram/test-expanded.wls
```

**Decision.** Retain the small certificate and stop for independent review. The growth question on 1494 remains open. The comparison does not establish mathematical originality, a minimum reader size or an advantage over every direct method. The 91 historical patterns remain sealed.
