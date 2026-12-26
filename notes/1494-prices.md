# Why three ways of pricing words fail on 1494

**The linear bound on one stay in Q remains open.** Two short words suffice to rule out the first three proposed additive prices, even used together. The obstacle is that the two outputs collectively reproduce every observation from the inputs and add two loops. A price bounded below cannot charge either loop a negative amount.

## What a successful price would buy

The [word formulation](1494-word-stays.md) turns a run of width changes
`SGG SGG SGGG SGGG SGGG` into a schedule of 21 waits. One period advances the time origin by 18 ticks. Start with a word beginning in B or C. Between successive non-A letters a distance of 1 modulo 3 calls for B, a distance of 2 calls for C, and a multiple of 3 is forbidden. Call these **rule words**.

Write $M(w)=\Psi^{21}(w)$, where $\Psi$ scans the word, appends A and strips leading As. Require a price drop only if the word is a rule word and the arrival times agree with Q strictly before tick 20. This checks the event at tick 1, all 21 waits through tick 19, and that the next event does not come early. Call such a period successful. The output is again a rule word and is three letters longer.

Suppose a natural-valued price satisfies

$$
P(w)\le C|w|+D \quad\text{on all rule words},\qquad
P(M(w))<P(w) \quad\text{on every successful period}.
$$

A stay of $T\ge20$ ticks leaves a stay of at least $T-18$ ticks on the new word. Each restart costs at least one unit of price. At most 19 ticks remain when a restart is no longer guaranteed. Hence

$$
T\le18P(w)+19\le18C|w|+18D+19.
$$

[Lean verifies the restart and both implications](../lean/SmallMachine1494QPrice.lean), including the transfer to a uniform linear bound on the initial bit width for integer inputs. No condition is imposed on ordinary steps outside Q.

## What the reader can see

| Level | Information available for a charge |
|---|---|
| 1 | The current letter |
| 2 | Also the preceding one or two letters, giving all adjacent pairs and triples |
| 3 | Also the scanner bit and the exact number of consecutive As immediately preceding the current letter |

At level 3 any **joint** function of this information is allowed. The bit starts at zero and flips on each B or C. The gap has no size limit. A short initial context distinguishes the start of a word. Charge the final context separately. A constant can be included in that last charge. Add all charges to obtain $P(w)$. Individual charges may be negative. We need only a common lower bound for the sum on rule words.

The 21 phases refer to successive applications of $\Psi$. One can even choose arbitrary intermediate scores. If they never increase, fall strictly somewhere in each successful period and return to the same scoring rule at phase zero, the phase-zero price must decrease over the complete period.

## Two periods, six extra observations

Both of these periods pass the exact check. Each pair of lines gives an input and its output.

```text
u   CACACBAAAAAAACACBBBBACBA          24
U   CACACBAAAAAAACBAAAACACACAAA       27

v   CACACBAAAAAAACACBBBBAAAACAAA      28
V   CACACBAAAAAAACACBBBBACACBBBBBBA   31
```

Count observations across $U,V$ together, then cancel those across $u,v$. Even the terminal charges cancel. The final contexts `(BA,0,1)` and `(AA,1,3)` trade places. Precisely six observations remain, each occurring once. The previous letters below are in reading order.

| Previous letters | Bit | Gap | Charge for | Context after reading |
|---|---:|---:|---|---|
| CA | 1 | 1 | C | AC, 0, 0 |
| AC | 0 | 0 | A | CA, 0, 1 |
| CA | 0 | 1 | C | AC, 1, 0 |
| AC | 1 | 0 | A | CA, 1, 1 |
| BB | 1 | 0 | B | BB, 0, 0 |
| BB | 0 | 0 | B | BB, 1, 0 |

After reading `CA`, the reader is in the first context. Reading `CACA` returns it to that context. Starting with `CBB`, the last two rows likewise return the reader to the same context after `BB`. Both families

$$
\mathrm{CA}(\mathrm{CACA})^n,\qquad \mathrm{CBB}(\mathrm{BB})^n
$$

obey the gap rule for every $n\ge0$. These are loops of the **price reader**. They need not be periods of the machine.

Write $d_C,d_B$ for the total charges of the two loops. Repeating a loop $n$ times adds exactly $n$ times its charge, including no change in the terminal charge. A negative value would drive the price below any fixed lower bound. Consequently

$$
P(U)+P(V)-P(u)-P(v)=d_C+d_B\ge0.
$$

Both periods cannot decrease. This also explains why the scanner bit fails to rescue a price based on triples. It can distinguish some individual changes, but pooling two transitions cancels the differences at the ends.

[Lean verifies](../lean/SmallMachine1494PriceBarrier.lean) both periods, the exact permutation of observations, both infinite families of rule words, the sign argument for signed integer charges and the phase argument. The same calculation works on paper for real charges. No linear upper bound is needed for the exclusion.

## How the examples were found

[Claude’s word](../claude/review/checks/structure-1494/qstay-rule.log) and [integer](../claude/review/checks/structure-1494/qwidth-1494.log) witness logs supply 222 distinct complete transitions, counting later periods of the same stay. Three useful checks emerged.

1. `CACAAAAAA` maps to `CAAAAAABACBA`. The letter counts gain one A and two Bs. Both can be repeated arbitrarily in rule words.
2. In the second period of the width-36 word, the output inserts three Bs into a long run of Bs. With two preceding letters available, the only extra observation is `BB` followed by B, three times. The scanner bit detects this insertion because three flips change the final bit.
3. A linear search for cancelling combinations gave 12 transitions whose surplus is one 36-letter loop. The replay checks this equality by integer counting. Varying endings after a common prefix produced the compact pair above.

The final proof uses explicit words and no optimization, maximality assumption or log entry. It makes no claim that either input is the complete column of an integer. A lower bound restricted to a smaller reachable domain, or a requirement to decrease only over several periods, would change the hypotheses. The agreed stop was a common obstruction to all three levels. No further level was tested.

## Follow-up on maxima

[Claude’s cancellation certificates](../claude/review/checks/q-prices/README.md) extend the additive obstruction to real inputs. [Maxima of two and three prices](1494-max-prices.md) pass the corrected finite test. Lean checks why a fitted cutoff suffices on any finite sample and why length alone cannot work at all widths.

## Replay

```sh
python3 -B experiments/SmallMachine1494Prices.py
python3 -B tools/lake_roots.py --check
lake build --wfail
lake env leanchecker SmallMachine1494Gap SmallMachine1494QPrice SmallMachine1494PriceBarrier
lake env lean experiments/Replay1494Prices.lean
```

The [Python replay](../experiments/SmallMachine1494Prices.py) uses only the standard library. The [Lean replay](../experiments/Replay1494Prices.lean) checks the printed examples and reports the axioms. See [prior work and scope](../PRIOR_ART.md#conditional-prices-for-one-period-of-q-on-1494).
