# D2.7 · What did the search discover on 315?

**OEL recovered one proof in two forms.** [Claude's review](https://github.com/smangano/numlogic/commit/fbca504) identified the precise relation between the archived prices. Lean now checks that their changes over any two ticks are identical. All three searches produced Lean-checked proofs that every nonnegative input eventually repeats. Guided search reached a proof first in this run. Random search recovered the very same measurement. The experiment therefore passes a real-machine rediscovery test and leaves the case for evolution as a discovery method open.

[Wolfram notebook](../wolfram/D27Discovery.nb) · [Protocol frozen before the searches](https://github.com/smangano/numlogic/blob/52174f5/orbit-evolution-lab/milestones/D27-protocol.md) · [Records](../examples/d2/d27-discovery.json) · [Synthetic regressions](D27-history.md)

## The assignment

A tick of machine 315 reads the binary digits of an integer from low to high, emits bits, discards the first emission and finishes on zeros. The machine itself has three states. The search received the six transition rows. Its job was to build a second machine that reads an input and measures something useful about it.

**What the designers supplied.** We knew [Claude's solution](../../lean/SmallMachine315Price.lean) and [M14](M14-regeneration.md) before choosing the language. We supplied a positive multiple of bit width, nonnegative arithmetic, a finite memory, four observation types and a criterion for a successful proof. The search could count occurrences of an event, remember whether it happened, take the parity of that count or inspect the final state. An event is a particular memory state reading a particular bit. A linear program chooses which observations receive nonzero coefficients. The resulting language already contains finite-state prices.

**What the program supplied.** It chose the memory transitions, observations, coefficients and comparison interval. The [stride heuristic](../oel/d27program.py) looks for the most frequent observed return period. Of the seeds 0 through 63, one ended at a fixed point and 63 showed period two within 32 ticks. That chose two. The proof checker supports strides one and two. We knew the heuristic's choice before freezing the comparison. The program received no answer tables or initial population taken from earlier proofs. All three winners used only event counts and a final-state test.

## Three searches, two prices, one proof

| Search | Distinct memories tried | LP calls | All-input submissions | Returned states | Lean result |
|---|---:|---:|---:|---:|---|
| Guided | 4,478 | 3,246 | 1 | 6 | [Proved](../examples/d2/D27Guided.lean) |
| Random | 10,112 | 4,163 | 1 | 6 | [Proved](../examples/d2/D27Random.lean) |
| Size order | 122,370 | 50,187 | 2 | 5 | [Proved](../examples/d2/D27Ordered.lean) |

Each method had the same cap of 144,261 memories and stopped at its first verified solution. The initial screen covers 0 through 63. Surviving proposals are refitted through 511. A separate finite graph check covers arbitrary input width. One proposal from size order made it through the samples and failed the graph check. No method exhausted the cap.

**Was the guided winner a fresh draw?** A repeat run recorded the origin of every accepted proposal without consuming extra random numbers. It reproduced the entire saved report, including the digest of each proposal stream. Guided tried 1,216 fresh draws and 3,262 offspring. Its winning proposal came from the breeding operation with parents numbered 3,362 and 3,486. This identifies the path through the code. It does not establish that both parents contributed a surviving transition or that the guidance caused the win.

**What limits the comparison?** The searches used one seed each. Guided and Random could reach six states immediately. In size order the 166,152 memories of sizes one through five already exceed the cap. [M14](../oel/price_search.py) tried 166,152 one-tick proposals and 122,370 two-tick proposals on 315. Size order reached the same two-tick candidate at exactly the same position. The reduction from 288,522 total attempts largely reflects the choice of stride. Proposal counts and solver calls also measure different work.

## Check the answer against the archive

The two [FOUND rows in Claude's earlier run on Neo](https://github.com/smangano/numlogic/blob/0e23dfb/claude/automata/results/neo/wdfa-315.txt#L14-L15) settle attribution. The archive reports two solutions in that run. The experiment says nothing about the completeness of the list.

- **Size order** exactly reproduced the first solution, also used in M14.
- **Guided** produced a reader with identical transitions, charges and end fees at states 0 and 5. Identifying them reproduces the second archived table entry for entry.
- **Random** produced different transitions and charges. Its total agrees with Guided on every canonical input.

The [archive test](../tests/test_d27.py) compares the recorded decimals exactly. The [Lean comparison](../examples/d2/D27Agreement.lean) proves that the Guided, Random and compact readers agree, that Size order equals M14, and that the two measurements order 1 and 2 in opposite ways. Thus one cannot be an increasing rescaling of the other. At input 68 the second measurement is also different from the first measurement evaluated one tick later.

The [agreement check](../lean/OELPriceAgreement.lean) uses seven reachable state pairs for Guided and Random. At any pair, appending a final one fixes the difference that can remain between their charges. Both possible next bits must preserve that difference after accounting for the charge on the bit. The empty word is checked separately. This is a canonical-word application of the reweighting identity in [Mohri, Pereira and Riley, PDF p. 8, equations (1)–(3)](https://cs.nyu.edu/~mohri/postscript/hbka.pdf#page=8).

### Why both prices give the same proof

Write $P_1$ for Size order and $P_2$ for Guided. For a positive integer $x$, let $c(x)$ be $+1$ when the number of trailing zeros in its binary expansion is even and $-1$ when it is odd. Set $c(0)=0$. The [formal comparison](../examples/d2/D27Agreement.lean) checks Claude's explanation for every input.

$$
P_2(x)-P_1(x)=2c(x),\qquad c(F(x))=-c(x).
$$

The first identity follows by reading the two prices together. Eight possible pairs of reader states suffice. For each pair, the difference on a positive remaining input has the form $a+b c(x)$. A low zero negates the slope and a low one fixes the sign. The checker verifies each transition and the final one.

The second identity follows from [315's scanner alone](../lean/OELPriceAgreement.lean). Before discarding the first output bit, starting states 0, 1 and 2 give output signs $+1$, $c(x)$ and $-1$ respectively. The six scanner rows preserve these formulas when the next input bit is read. In particular, every return of a positive input takes an even number of ticks. This is a weaker conclusion than the existing [cycle classification](../../lean/SmallMachine315Classification.lean) and uses no price.

The offset cancels when we add consecutive prices. Both readers therefore give the same quantity $Q(x)=P(x)+P(F(x))$. Its one-tick change is $P(F^2(x))-P(x)$, identical for both readers. They can order two seeds differently yet give precisely the same proof of nonincrease. This explanation came after the frozen experiment. The search chose two ticks by sampling and did not discover the phase law.

### Try 68 in the notebook

| Value along the orbit | 68 | 102 | 153 |
|---|---:|---:|---:|
| Binary width | 7 | 7 | 8 |
| First price, Size order and M14 | 12 | 10 | 8 |
| Second price, Guided and Random | 14 | 8 | 10 |
| Trailing zeros | 2 | 1 | 0 |
| Second price minus first | +2 | −2 | +2 |

In **Prices**, both readers lose four units over two ticks. Their adjacent sums agree at both positions, falling from 22 to 18.

Reading 68 low bit first gives 0, 0, 1, 0, 0, 0, 1. The Guided reader charges 1, 2, 3, 1, 2, 2, 3 and finishes with no extra fee. The sum is 14. Check this in **Bit scan**. The next two values have prices 8 and 10. The increase from 8 to 10 is allowed. What matters is that 10 is at most 14.

Every bit costs at least one unit. If the price at the start is P(x) and one tick later is P(F(x)), the two inequalities

$$
\operatorname{width}(F^{2k}(x)) \le P(x),\qquad
\operatorname{width}(F^{2k+1}(x)) \le P(F(x))
$$

bound the whole orbit. There are only finitely many integers of bounded width. A deterministic orbit in that set eventually repeats. This proof alone does not identify its cycle. That uses the [separate classification](../../notes/315-independent.md#why-every-positive-input-reaches-a-two-cycle).

## What was checked

The [search](../oel/d27search.py) and [compiler](../oel/d27program.py) construct a reader. The [M14 checker](../oel/priced.py) tracks prefix differences. An independent [Lean referee](../lean/OELPrice.lean) bounds suffix differences, handling a zero remaining image separately. The [bridge](../oel/d27lean.py) rebuilds the generic scanner definitions, checks each generated theorem, runs the kernel checker and audits the axioms. The previous 315 solution is outside this dependency chain. Lean checks the compiled readers. Python and Wolfram check the translation from the proposed observations to those readers.

The two [history-counter fixtures](D27-history.md) exercise state-dependent memory. In both cases different histories have the same visible endpoint and different hidden counters. Both also have a direct proof with the wider visible inequality $3L+2R\ge0$. Hidden history can be useful in a restricted language without being logically indispensable. See [Lamport, *Refinement in State-Based Formalisms*, PDF p. 7](https://lamport.azurewebsites.net/pubs/refinement.pdf#page=7) for the history-variable distinction. A scanner price is a function of the complete input even though its evaluation uses memory during the scan.

## Reproduction

Run from `orbit-evolution-lab`. Checking the saved records needs no SciPy. A fresh search uses SciPy and Lean. The recorded search used Python 3.13.9, SciPy 1.16.3 and Lean 4.29.0. Different solver versions can select different solutions of the same linear program.

```sh
python3 -B -S d2.py discover-315 --check examples/d2/d27-discovery.json --replay
python3 -B -S d2.py history-regression --check examples/d2/d27-history.json --replay
python3 -B -S -m unittest discover -s tests -p 'test_d27*.py' -v
WolframKernel -noinit -noprompt -script wolfram/D27DiscoveryTest.wls
```

`--check` authenticates the published trace by its digest, checks integer certificates and compares prices. Add `--replay` to repeat the kernel checks. To regenerate the proposals, verify every recorded result and log the guided winner's origins, use a SciPy-enabled interpreter.

```sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 python3 -B d2.py discover-315 --check examples/d2/d27-discovery.json --repeat
```

Without `--check` the command emits a new report and checks all winners in Lean. To export one checked Lean file use `--check examples/d2/d27-discovery.json --lean guided`. Choose **Evaluation → Evaluate Notebook** in [D27Discovery.nb](../wolfram/D27Discovery.nb) for the offline comparison.

**Decision.** The real-machine proof and verification infrastructure worked. Both archived prices reduce to one proof under the phase comparison. No new proof principle or repeatable advantage for guided evolution has been established. Stop at this comparison.
