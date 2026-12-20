# Which rule pairs should we check after both pass the probes?

[M08 brief](milestones/M08-decision.md) · [M06 development results](OBSERVERS.md#what-did-the-small-score-add) · [Source ledger](../PRIOR_ART.md#learning-from-deceptive-machines) · [Review request](https://github.com/smangano/numlogic/pull/13)

**Hold for independent review.** If we can afford to check only 200 of 20,000 surviving pairs, does the gap between their worst small descent times find more genuine splits than simple alternatives? A useful score would help someone choose examples to investigate. The [historical replay](HISTORICAL.md) already makes a complete check practical at this scale. Saving work on a future, more expensive screen would require separate evidence.

## The question

A rule passes a start if it reaches a value **strictly below that start** within 32 updates, including the last one. Use exact integers throughout. Both rules must pass every start from 2 through 255. A **hit** means that exactly one rule also passes every start through 4,095. A miss at 32 says nothing conclusive about eventual descent.

For a set of starts $S$, let $M_A(S)$ be the latest first descent of rule A over $S$. Freeze the score

$$D(S) = |M_A(S) - M_B(S)|$$

on [M06's 64 fixed small starts](orbitlab/observation_run.py) before using any larger inputs. For example, first descent times of $(1,3)$ and $(3,1)$ give zero even though both times change. A count of changed times would give two. Either could be a better predictor.

The evaluator then checks [24 larger starts](orbitlab/historical_sample.py) on each side. A failure proves that side fails the full test. If both fail, the pair is a known negative, even if they fail on different starts. If only one fails, the other still needs checking. Those pairs belong to the existing probe strategy. **Rank only pairs where both pass all 24.** The small scorer never sees the larger traces. The final selection depends on both widths, so it cannot establish prediction from small inputs alone.

## What the old data can tell us

Recounting the pinned M05 records gives the following table. The two rightmost columns distinguish two ways a pair can be a negative.

| Rules missing at least one probe | Pairs | Hits | Both pass full test | Both fail full test |
|---|---:|---:|---:|---:|
| Neither | 19,900 | 21 | 19,867 | 12 |
| One | 61 | 59 | 0 | 2 |
| Both | 39 | 0 | 0 | 39 |

The old exclusive-or flag left 19,939 unflagged. Removing the 39 known negatives gives **21 hits in 19,900 pairs** (0.106%). [M06's ten extra hits](OBSERVERS.md#what-did-the-small-score-add) came from a top 100 chosen across *all* 20,000 pairs after we had explored the data. We have no independent result for the proposed ranking.

| Edit among double passes | Pairs | Hits | Negatives | Exact families | Families with a hit |
|---|---:|---:|---:|---:|---:|
| Literal | 3,685 | 0 | 3,685 | 3,537 | 0 |
| Binary operator | 7,454 | 15 | 7,439 | 7,123 | 15 |
| Shift amount | 6,244 | 5 | 6,239 | 5,609 | 5 |
| Shift direction | 2,517 | 1 | 2,516 | 2,517 | 1 |
| Total | 19,900 | 21 | 19,879 | 18,786 | 21 |

Uniformly drawing 199 pairs here would yield **0.21 expected hits**. Even a single hit looks like a 4.76-fold improvement. Restricting a random draw to operator edits alone raises the expectation to $199(15/7454) \approx 0.40$. That comparison uses edit metadata. It illustrates why we should check whether the score does more than favor one kind of edit.

An [exact family](orbitlab/pairs.py) fixes the ordered tree except for the edited token. Four binary operators give at most six unordered pairs. If $p$ operators pass the full test, at most $p(4-p)\leq4$ pairs split. A shift direction offers a single pair. For a literal or shift amount, adjacent choices from 1 to 7 give at most six pairs, all potentially crossing a pass/fail boundary if verdicts alternate. Any family could supply only negatives. Eligibility can only remove pairs. Taking one pair per family caps its contribution at one hit or one negative.

## Closest prior work

I checked the papers and read the linked code at the indicated revisions. I did not reproduce those studies. The comparison builds on the [earlier review of feedback and rare positives](../PRIOR_ART.md#learning-from-deceptive-machines).

| Primary result or implementation | What transfers and where the argument ends |
|---|---|
| [Andoni et al., Table 4, DisjSet](https://groups.csail.mit.edu/sdg/pubs/2002/SSH.pdf#page=12) | Moving from scope 3 to 4 detects 89.78% then 95.77% of mutations despite 100% statement and branch coverage at both scopes. The aggregate change gives no ordering of survivors. |
| [Schuler and Zeller, §§6.4, 7.3 and Table XI](https://www.st.cs.uni-saarland.de/publications/files/schuler-stvrbis-2013.pdf#page=15) and [JAVALANCHE coverage counts](https://github.com/david-schuler/javalanche/blob/dd68852cf8b1891adc4827426005ff3d0afabda9/src/main/java/de/unisb/cs/st/javalanche/coverage/CoverageAnalyzer.java#L650-L724) | Of 140 undetected Java mutations, 77 were manually judged non-equivalent. Among those the coverage metric classified as non-equivalent, the highest-impact quarter had 93% precision. Counting changed descent ticks adapts their idea of counting affected methods. Here even two different outputs can both pass or both fail. |
| [Cross-project predictive mutation testing, §II and Table II](https://lingming.cs.illinois.edu/publications/icst2019b.pdf#page=3) | Predicting which mutations a test suite detects has been studied with static and dynamic features. Our scorer has no source or test coverage data. Both members have already passed the known tests. |
| [Nguyen et al., §§2, 5 and Table 1](https://proceedings.mlr.press/v139/nguyen21f/nguyen21f.pdf#page=2) and [simulation setup](https://github.com/KrisNguyen135/multifidelity-active-search/blob/acd92bdf513ea5b8eb3dafb87086c1c89f00be02/as_async/run_sim.m#L13-L83) | They maximize confirmed finds with cheap and expensive queries. Their experiments start with a known positive at both levels and budget 300 expensive queries. Here a fixed shortlist receives no feedback, and the earlier tests are exact on subsets. |
| [BigBind, virtual screening and Table 1](https://pmc.ncbi.nlm.nih.gov/articles/PMC12951470/) | Reranking the top 10% from one model with a second model gave median top-1% enrichment of 1.41 versus 1.81 and 1.88 for the individual models on LIT-PCBA (default GNINA). Combining useful screens can disappoint. The table labels these values as enrichment. |

**Gap.** One rule passing and one failing implies that some start distinguishes their descent verdicts. The converse fails when the two rules fail on different starts. Neither mutation detection nor the earlier global shortlist establishes that a difference of maxima ranks these conditional hits well on unseen families. The remaining question is empirical and specific to this distribution. The search establishes no claim of originality.

## Proposed test for Claude to challenge

**No fresh draw yet.** These are proposed spending limits and decision criteria. Freeze the protocol, code revision, runtime, random streams, exclusion lists and score definitions on the board after review and before generating anything.

1. **One feasibility block.** Use the [M05 grammar and edit order](orbitlab/historical_sample.py) at revision [c908f5c](https://github.com/smangano/numlogic/blob/c908f5c/orbit-lab/orbitlab/historical_sample.py), replacing only the generator seed with 81201 and the proposal limit with 400,000. Depth three, optional parity branches, literals and shifts 1–7. Draw one edit only after a parent passes the small test. Keep the first 20,000 qualifying double passes in proposal order, subject to the exclusions below. No resampling from successful edits. The historical CLI is pinned to seed 1219 and cannot run this protocol.
2. **Protect the split.** Before probing, exclude exact families and either endpoint seen in M05, public controls or previous development batches. Exclude reversed pairs and any shared family or endpoint with a retained pair. Keep the first qualifying representative. Generate no descendants. Retire the whole attempted block, including rejects and any known relatives, from confirmation. Record original trees, unordered IDs, masked contexts, endpoints and ancestry on the evaluator side. Similar expressions can still compute the same function. Claim separation only for the recorded identities.
3. **Separate observations.** For every small-eligible candidate surviving the identity checks, seal the 64-start scores before probing. Give the small scorers only anonymized paired first-descent ticks. Compute the probes directly on both members, without reading the full label. The [historical shortcut](orbitlab/historical_evidence.py) first finds full failures and skips redundant probes, which is valid only for the old recount. Freeze every shortlist before checking the remaining starts.
4. **Independent answers.** Check both rules on every remaining start with the [bounded sweep](orbitlab/historical_sweep.py), stopping each side at its first miss. Verify every hit and the union of the first 200 per ranking (including boundary ties) with the [general evaluator](orbitlab/comparison.py) at `small_cutoff=256, cutoff=4096, deadline=32, horizon=32`. Verify the two passes at the small cutoff, both full verdicts and first misses. Stop on any discrepancy or unknown. Keep original starts, deadlines and probe lists fixed.
5. **Reserve confirmation.** A successful feasibility block could justify a separate reviewed repeat with new families and streams at 8→12 bits. Reserve 12→16 bits and unrelated lineages for a later transfer test. No claim about those widths from this block. Never tune or evaluate a learner on this block.

### How to compare

Rank descending. The primary measure is expected hits in 200 slots. For each tied group with $h$ hits among $m$ pairs, taking $t$ slots contributes $th/m$. Report raw hit counts, tie sizes and the range over tie orders. As a secondary diagnostic, report the fraction of hit–negative comparisons won, counting ties as half (AUC). AUC is undefined without both classes and cannot rescue a poor shortlist.

| Access | Compare against |
|---|---|
| No observations | Uniform choice from the very same double passes. With $H$ hits the expectation is $H/100$. |
| Same 64 starts | Count starts with different first-descent ticks. Separately rank by the larger of the two maxima to test whether proximity to the deadline alone suffices. |
| Edit metadata, evaluator only | Shuffle within each edit kind while preserving the candidate's expected slots $k_e$ per kind. Expected hits are $\sum_e k_e H_e/N_e$ for nonempty kinds. Also report operator-first ranking. |
| Already queried, broader access | Apply the same gap separately to all 254 small starts and to the 24 probe starts. The original probe **flag** is constant here. The descent times need not be. |

### Cost and decision

For $H$ hits, even a perfect ranking can return only $\min(200,H)$. Transferring the old proportion mechanically gives about 21 hits and 19,979 negatives. Excluding familiar trees and allowing one representative per family changes the distribution. We have no guarantee of that rate or of filling the block. M05 needed 144,383 proposals for 20,000 eligible pairs before these extra restrictions.

| Work per pair reaching a stage | Maximum rule updates |
|---|---:|
| Small eligibility, both rules | $2 × 254 × 32 = 16{,}256$ |
| Fixed 64 starts if separately replayed | $2 × 64 × 32 = 4{,}096$ |
| Larger probes | $2 × 24 × 32 = 1{,}536$ |
| Exact answer after both screens | $2 × (4096 - 256 - 24) × 32 = 244{,}224$ |

Recording first-descent ticks during eligibility and probing would let **all** the timing scores reuse those updates. Record caching, elapsed time, rejected proposals and actual ticks separately. Checking 200 nominations costs at most 48,844,800 additional updates. Auditing all 20,000 for evaluation can cost 4,884,480,000, plus independent replay. A full general replay costs up to $2 × 4094 × 32 + 4$ updates per pair including the check at 0 and 1. Charge it separately even if a tie covers the entire pool. A deployed shortlist needs no AUC audit.

- **Stop before collection** if prior work settles the question, an allowed shortcut supplies the answer or independent review defeats the rationale.
- **Stop for scarcity** if the cap is reached short of 20,000 survivors or they supply fewer than 15 hits. Do not add proposals, change the cutoff or switch to an easier subgroup.
- **Proposed practical hurdle.** Require at least five more expected hits than the best listed comparison in the same 200 slots. That amounts to one extra confirmed example per 40 checks. With only 15 hits available, even five extras consume a third of the entire supply. These are judgment calls for review, without a significance or power claim. Report paired differences and cost even on failure.
- **Stop on a smaller gain.** If the hurdle is cleared, request review of an independent replication. This alone would give no evidence that training improves on the fixed score. M09 still needs a separate explicit decision.

## Reproduce the historical counts

From `orbit-lab/`, use the full [M05 records](HISTORICAL.md#replay-the-full-historical-screen). If missing, create them once with `mkdir -p runs` and `python3 -B -m orbitlab historical --full --records runs/eligible.jsonl`. This recount accepts only the original full checksum and runs no orbits. The first output groups by number of rules missing a probe and number passing the full test. The remaining lines give pairs, hits, families and families containing a hit.

~~~sh
python3 -B - runs/eligible.jsonl <<'PY'
from collections import Counter, defaultdict
from hashlib import sha256
import json
from pathlib import Path
from sys import argv
from orbitlab import Rule, describe_pair
from orbitlab.historical import FINGERPRINTS

raw = Path(argv[1]).read_bytes()
if sha256(raw).hexdigest() != FINGERPRINTS["full"]["records"]:
    raise SystemExit("Expected the unmodified full M05 records")
cells, by_edit = Counter(), defaultdict(Counter)
for line in raw.splitlines():
    row = json.loads(line)
    misses, passes = sum(row["probed"]), row["first"].count(None)
    cells[misses, passes] += 1
    if misses == 0:
        a, b = row["rules"]
        pair = describe_pair(Rule("A", a), Rule("B", b))
        by_edit[pair["edit"]["kind"]][pair["family_id"], passes == 1] += 1
print(sorted(cells.items()))
for kind, c in sorted(by_edit.items()):
    print(kind, sum(c.values()), sum(n for (_, hit), n in c.items() if hit),
          len({f for f, _ in c}), len({f for f, hit in c if hit}))
PY
~~~
