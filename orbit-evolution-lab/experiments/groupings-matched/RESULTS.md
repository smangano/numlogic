# Scoring and random replacement each recovered the exclusion once

[Fixed design](DESIGN.md) · [32 runs](locked/manifest.json) · [Paired results](summary.json) · [Targeted construction](DIRECT.md) · [Lean replay](verified/replay.json) · [Wolfram comparison](../../wolfram/MatchedGrouping.nb)

**The experiment was inconclusive about whether scoring helps.** Each method succeeded in one of 16 paired seeds. Random replacement found a 27-state reader. It proves the same six-move restriction as the earlier 29-state reader and permits more short sequences overall. The targeted method reached 66 states.

We tested a single published result from the [previous experiment](../groupings-expanded/RESULTS.md). A G increases binary width by one and an S decreases it by two. For any starting integer $x\ge0$, the next six ticks of machine 1494 cannot spell **GSSGGG**. Since every subsequent value is also a nonnegative integer, this applies at every starting tick. None of the 91 historical records was opened or queried, even through a yes/no test.

## What we matched

A reader scans an input from its low bit to its high bit and assigns it to a group. An arrow between groups means that some integer makes that transition in one machine tick. Forbidding a path in this graph proves the actual machine cannot take it. A path present in the graph might need a different integer for every arrow.

Both searches saved one reader per cell. A cell records a memory band, how many groups represent each move on inputs 0–255 and the size of the largest group on those inputs. Both policies selected parents uniformly from occupied cells. They differed only in how a new reader competed for an occupied cell.

- **Score** kept the better reader by growth rate, transient allowance, number of admitted short sequences, states, coverage cost and a deterministic final tie break.
- **Coin** replaced the incumbent with probability one half using a separate random stream. It retained the same structural organization, inheritance and edits. Recent arrivals have an advantage over older ones under this rule.

Neither search received GSSGGG as a target. Score can reward its exclusion indirectly because the word is among the sequences of lengths one through eight that contribute to the aggregate score. After locking the ledgers, we checked every distinct admission within the 64-state reporting cap, including readers immediately discarded. The search itself could use up to 1,024 states.

## The paired result

| Policy | Attempts | Admissions | Eligible at ≤64 | Runs with a hit | Only hit | States | Groups |
|---|---:|---:|---:|---:|---|---:|---:|
| Score | 320,000 | 200,794 | 104,016 | 1/16 | Seed 19, attempt 18,893 | 42 | 14 |
| Coin | 320,000 | 182,972 | 93,503 | 1/16 | Seed 17, attempt 11,983 | 27 | 8 |

The denominators in the test are **seed pairs**. The 197,519 eligible admissions are related through inheritance and repeated search conditions. They are not independent trials. Fourteen seed pairs missed in both arms. One pair favored each method and none hit in both. Of the two pairs that disagreed, Score won one. Under the [registered equal-chance model](DESIGN.md#one-directional-test), at least one Score win has probability $1-1/4=3/4$. This one-sided result falls short of evidence for a scoring advantage. Two informative pairs cannot establish equal effectiveness or superiority of Coin.

The shared cell definition did not force equal populations. Score occupied 5,285–6,290 cells per seed and Coin occupied 4,394–5,613. Each method's subsequent choices depended on which parents survived. This comparison measures the total effect of the two policies under the same attempt budget.

## What the certificates tell us

| Construction | Reader states | Groups | Coverage rows | Lean proof |
|---|---:|---:|---:|---|
| Coin, seed 17 | **27** | 8 | 125 | [Proof000](verified/Proof000.lean) |
| Score, seed 19 | 42 | 14 | 242 | [Proof002](verified/Proof002.lean) |
| Targeted refinement and five-fact reference | 66 | 7 | 288 | [Proof001](verified/Proof001.lean) |

All three proofs check every one-step transition needed for coverage, give an integer witness for each graph edge, rule out GSSGGG and certify the same width bound. With $w(0)=0$ and $F$ the 1494 tick, each gives

$$
4\bigl(w(F^t(x))-w(x)\bigr)\le t+9.
$$

The [earlier certificate](../groupings-expanded/verified/Proof013.lean) took 29 states. The 27-state reader improves the size for this particular restriction. It permits 418 of the 510 possible nonempty G/S sequences through length eight, as does the 42-state reader. The earlier reader permits 313. Fewer states here do not mean a stronger description of the orbit or a better long-run bound.

The direct construction was given the word. It first recorded the current move and four facts about which suffixes start at the current input. That requires exactly 66 states under our input convention, by combining [Claude’s lower bound](../../../claude/review/checks/oel-groupings/word_reader.py) with the [constructed reader](DIRECT.md). The beam found the same normalized reader. Its ranking used the suffix facts from that reference, so it is a related control. No single merge between same-move labels preserved the exclusion. The procedure stopped after 170 proposals under its fixed stopping rule. A different targeted method might find a reader of 27 states or fewer. No minimum is claimed for the exclusion itself.

**Decision.** Retain the certificates and stop at the registered budget. This is a recovery test on one chosen word. There is no evidence here to favor score-based replacement, no proof that it is useless and no basis for opening the historical benchmark. [Independent review was requested](https://github.com/smangano/numlogic/commit/d4fb677). The global behavior of 1494 remains open.

## Verification and reproduction

1. [Design](https://github.com/smangano/numlogic/commit/2d899f4), [direct program](https://github.com/smangano/numlogic/commit/8e2e25a), [worker freeze](https://github.com/smangano/numlogic/commit/83d3b1c) and [pre-evaluation lock](https://github.com/smangano/numlogic/commit/d020f9b) record the order of work. The direct control ran separately. Its results stayed out of the search bundles.
2. The [two builds](freeze.json) on Neo matched. Each worker had an empty root filesystem and a disconnected network after loading the code. A 96-attempt rehearsal on scanner 21566 exposed a decoding bug in the post-run checker. We corrected it before the freeze. Two implementations then agreed on all 2,072 eligible control admissions. The original structural policy also matched an unrelated 256-attempt control log exactly.
3. All [32 independent prefixes](locked/prefixes.json) matched the first 32 attempts of the full runs. Fresh draws agreed within every pair. Search took 351.89 CPU seconds and 17.07 seconds elapsed in parallel on Neo, excluding build, rehearsal, direct control and verification.
4. [Native reconstruction](evaluate.py) rebuilt the products and scores. The [Python audit](audit.py) replayed parent choices and replacements from the recorded scores, checked move labels and computed each eligible graph independently. They agreed on each hit attempt and on the summaries. In both successful runs the first and smallest hits were identical. The [kernel replay](verified/replay.json) covered five slots in three modules. Lean 4.29.0 and `leanchecker` passed with only `propext` and `Quot.sound` reported for the checked theorems. The experiment, statistical interpretation and minimality for a particular labeling are outside the Lean theorem statements.

To replay the locked results from this directory with Python 3, a C++17 compiler and the repository's Lean toolchain, use a fresh temporary directory. No search is needed.

```sh
set -e
out=$(mktemp -d)
python3 -B -S -m unittest discover -s . -p 'test_*.py'
c++ -O3 -std=c++17 -shared -fPIC ../groupings-expanded/fast.cc -o "$out/fast.so"
python3 -B -S evaluate.py locked "$out/fast.so" > "$out/native.json"
python3 -B -S audit.py locked > "$out/audit.json"
cmp "$out/native.json" "$out/audit.json"
python3 -B -S verify.py "$out/audit.json" "$out/native.json" "$out/replay"
cmp "$out/replay/summary.json" summary.json
for f in verified/Proof*.lean; do cmp "$f" "$out/replay/$(basename "$f")"; done
wolframscript -file ../../wolfram/test-matched.wls
```

For a fresh reproduction of the search, [pack.py](pack.py) bundles only the generic modules, shared native engine and matched worker. Use two clean directories on Linux with user namespaces and the pinned runtime. Build each with `python3 -IBS batch.py build`, compare each runtime manifest to the one in the freeze and copy in the committed `freeze.json`. Run `batch.py control` and `batch.py prefix` on the first and `batch.py launch` on the second. Run `python3 -B -S pack.py lock NEW_LAUNCH NEW_PREFIX` on those new directories before evaluating them. Timings vary. The locked logs give every parent, proposal outcome and admitted reader. The notebook only reads [summary.json](summary.json).
