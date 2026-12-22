# M14 · Recovering four known proofs from six scanner rows

[Project](../README.md) · [Fixed plan](../protocol/regeneration.json) · [Results](../examples/rediscovery.json) · [Proof packets](../examples/m14/) · [Notebook, section 8](../wolfram/README.md#read-the-m14-results)

**Four verified proofs of eventual repetition, three exact reader matches.** Each proof covers every nonnegative starting value with no time limit on the orbit. On 9450 the search found a different three-state ranking. The other three machines reproduced the known transitions, charges or output digits, and timing. The comparison concerns the mathematical readers. Proof formats and internal verification graphs can differ.

This is a retrospective test of what the lab can generate and check. We knew the proof families when designing the experiment. It used deterministic enumeration, no evolution, no inherited library and no new targets. The [review](https://github.com/smangano/numlogic/commit/cdab84e) explains why reuse remains a separate question.

## What happened

| Machine | First verified reader | Binary attempts | Priced attempts | Exact submissions | Seconds |
|---|---|---:|---:|---:|---:|
| 14252 | 2 states, return or descent | 879 | — | 1 | 0.002 |
| 9450 | 3 states, return or descent | 59,059 | — | 1 | 0.051 |
| 23649 | 3 states, price after one tick | 140,200 | 190 | 1 | 0.414 |
| 315 | 5 states, price after two ticks | 140,200 | 288,522 | 2 | 113.173 |

The first run used the Mac Studio, Python 3.13.9 and SciPy 1.16.3. A second fresh run reproduced the same counts and byte-identical packets for all four controls. Times are elapsed per scanner through generation and in-search checking. They exclude the separate replay. One binary attempt is a complete reader and timing. One priced attempt is a transition table and gap with coefficients still to fit. They differ in cost and the counts have no direct conversion to [M13's typed attempts](../DISCOVERY.md).

For **315** two sample fits reached the exact procedure. The first passed the inputs through 511 but did not produce a certificate. The fallback solver returned no fit on that shape. The second fit passed the all-input check directly and exactly matches [the archived solution](../../claude/automata/certs/315.json). The sample supplied both winning price proposals, including [23649's state price](../../notes/23649-state-price.md). The all-length checks are what establish the theorems.

### Why the 9450 difference matters

For the [two binary controls](../../notes/three-table-arguments.md#why-the-search-missed-two-checkable-proofs), the lab proves for every input $x$ that either $F^3(x)=F(x)$ or $R(F(x))<R(x)$. A strictly decreasing sequence of natural numbers must stop. When descent fails the first alternative gives a repetition.

On 9450 the path from 6 is $6,3,1,2$. Since ticks one and three differ, descent is essential. The [previous rank](../../claude/review/table-reading/9450.claim.json) falls from 4 to 3. The [generated rank](../examples/m14/9450.json) falls from 6 to 3. Renaming the reader's states could not change the score. Both certificates prove eventual repetition. Neither certificate alone establishes the sharper entry deadline in the hand proof.

![Interactive example showing a rank decrease on 14252](../wolfram/rediscovery.png)

## Search procedure

The [plan](https://github.com/smangano/numlogic/commit/147ab27) was committed before the experiment. The [runner](../rediscover.py) decodes each machine as six base-six digits, low digit first. Each digit is twice the next state plus the emitted bit. Both searches receive only those rows. They start at state zero, use the same schedule on every scanner and stop at the first verified proof. Every input word is read low bit first, with zero represented by the empty word. The scanner flushes on zeros and discards the first emitted bit.

1. [Binary search](../oel/rank_search.py) enumerates reachable readers with one to three states, all output masks, and all delays and positive periods summing to at most four. Numbering states by first use avoids permutations. A failed comparison on 0 through 63 rejects a candidate. Every remaining candidate goes to the unchanged [M11 product procedure](../PRODUCTS.md). M13 could submit only one-state binary ranks.
2. [Price search](../oel/price_search.py) tries reachable readers with one to five states and gaps one and two. This extends the sliding histories of [M11](../WEIGHTED.md) to independently chosen transitions. Charge a positive price per bit and a nonnegative fee for the final state. The number of bits is at most the price $P$. If $P(F^g(x))$ never exceeds $P(x)$, the first $g$ prices bound the widths in their respective time classes. A deterministic orbit in a finite set must repeat.
3. For each shape, counts of edge visits and the final state make each sample comparison a linear inequality. The search checks 0 through 63 then 0 through 511, minimizes the sum of coefficients, converts rational approximations to integer prices by common scaling and submits them to the exact check. If that fails, it can call [the existing general linear program](../../claude/automata/wdfa.py) on that shape. No successful candidate used the fallback. A failed fit cannot exclude a mathematical solution.

## What the price checker verifies

The [integer checker](../oel/priced.py) uses the scanner product and the two ways of counting the image already used for binary ranks. It delays the output of each scanner by one wire. For a prefix, track two differences against the bit charges paid on the input so far.

* The full image pays for every emitted bit, with no final fee yet.
* The trimmed image pays only through the latest emitted one, including the fee there. With no one, it pays the empty word's fee.

An emitted zero extends the full score but leaves the trimmed image price unchanged. A one makes all previous zeros significant and replaces the trimmed price with the new full score plus its final fee. Stop only at the empty input or just after a one. Feed another $2g$ zeros through the scanners to finish all emissions without charging input padding. The last one determines which difference contributes, and the input final fee is subtracted.

The producer finds integer upper bounds on those differences. The checker reconstructs the graph from the rows and proposed measurement, retains paths that can end, verifies the initial values and every edge inequality, and checks a nonpositive difference at every possible ending. Tight paths witness the stated bounds. This covers arbitrary lengths. The checker shares graph semantics with the producer and does not invoke the optimizer. A [second implementation](../../claude/automata/check_wdfa.py) that guesses both word endings separately also verified both priced readers with maximum increase zero.

The new packets use exact Python finite checks. The repository already contains Lean proofs for [315](../../lean/SmallMachine315Price.lean), [23649](../../lean/SmallMachine23649.lean) and [14252 and 9450](../../lean/SmallMachineAlternatingTail.lean). We did not translate the new packets into Lean.

## Reproduce

From `orbit-evolution-lab/` with Python 3.10 or later, replay the published proofs without SciPy. This checks packet digests, links to the requested scanners, certificate validity and consistency of the reported counts. Repeating the search is necessary to reproduce the counts themselves.

```sh
python3 -B rediscover.py --verify examples
python3 -B -m unittest discover -s tests -v
```

Use an environment with SciPy to generate new packets. Choose a fresh directory. The fallback uses the repository's existing automata code. A different solver version can choose different prices. To reproduce this run on the Studio the interpreter was `/opt/homebrew/anaconda3/bin/python`.

```sh
python3 -B rediscover.py --out runs/my-controls
python3 -B rediscover.py --verify runs/my-controls
diff -r examples/m14 runs/my-controls/m14
```

**Decision.** The capability check passed. Preserve the four cases as regression controls. The known proof comparisons concern eventual repetition only. No claims about new machines, the benefit of evolution or reuse follow from this run. The [previous delayed-reuse proposal](M14-reuse.md) remains on hold.
