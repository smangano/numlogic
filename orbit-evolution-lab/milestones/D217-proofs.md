# D2.17 · Supplying the missing lemmas

[Plan and sources](D217-protocol.md) · [Interactive notebook](../wolfram/D217Proofs.nb) · [Run the examples](../wolfram/README.md) · [Proof data](../examples/d2/d217/report.json) · [Local checks](../examples/d2/d217-local.json)

**A proposal can now state the missing idea.** It can define a quantity, formulate and prove general lemmas about it, and ask the lab to establish a specific premise. The same compiler checks a clock argument, two elementary scanners and a proof about machine 315. The compiler has no clock induction rule or completed 315 proof.

**We wrote these proposals by hand.** The lab established that the arguments work. It has yet to choose the useful measurement or induction for itself. There were no model calls, fees or reserve access.

## The most informative example

On 315, suppose the solver can find a price $P$ for each binary word such that

$$P(F(F(x))) \le P(x), \qquad x < 2^{P(x)}.$$

The first comparison skips a tick. It allows the price to rise at the next tick. The [submitted program](../examples/d2/d217-inputs/bridge.json) introduces a new measurement

$$C(x)=\max(P(x),P(F(x))).$$

After one tick, the middle price stays in the pair. The new price cannot exceed the one that just left. Therefore $C(F(x))\le C(x)$. Starting at 4 illustrates the distinction.

| Tick | Value | Price now | Price next | Larger price |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 4 | 4 | 6 | 6 |
| 1 | 6 | 6 | 4 | 6 |
| 2 | 9 | 4 | 6 | 6 |
| 3 | 14 | 6 | 4 | 6 |
| 4 | 9 | 4 | 6 | 6 |

The proposer supplies a lemma called `cap`. By ordinary induction, if each value of a sequence is at most its predecessor, then every value is at most the first one. **Exactly the same lemma** appears in the [halving proof](../examples/d2/d217-inputs/half.json). Here the sequence is $C(F^i(x))$. Consequently the orbit stays below $2^{C(x)}$. Some value must repeat in that finite range.

The [negative control](../examples/d2/d217-inputs/stride.json) changes only the definition of `ceiling` to the current price. Lean fails in the lemma `drop`. The first step in the table is a concrete counterexample to that proposed lemma. A failed tactic by itself would establish no such counterexample.

### Who supplied what?

* We supplied the maximum, the induction and seven of the ten destinations from the known [M14 reader](../examples/m14/315.json). The [sketch](../examples/d2/d217-inputs/sketch.json) leaves positions 3, 6 and 7 blank, counting from zero.
* The solver considers the three blanks in order. There are $5^3=125$ fillings. At the fourth filling a concrete obstruction takes 16 to 36 in two ticks. The sixth, $(0,1,0)$, works. Five attempts give a budget miss. This is a favorable, deliberately chosen regression example.
* The lab fits the charges and end fees and reconstructs the credit table. For the combined argument, [the adapter](../oel/d217lean.py) removes the global width and repetition theorems from the pricing library. The submission receives only `cost`, `dropCost` and `fitsCost`. Lean checks the local facts and the rest of the proof separately.
* [D2.14](D214-rediscovery.md) already proved repetition from a sampled price. The sliding maximum illustrates composition and reuse. It gives no new classification of 315.

## Fourteen controls

| Cases | Expected result | What they exercise |
| --- | --- | --- |
| clock | Proved | An arbitrary clock advances modulo $g$. Returning after $n$ ticks forces $g$ to divide $n$. |
| broken, missing | Rejected | Adding one to the phase breaks the base case. Removing `cancel` leaves an unknown name. |
| half, escape | Proved | Halving 7998 has bounded orbits. On 21566 a submitted state credit proves escape from 0 without calling `Increases`. |
| swap | Rejected | The exact same escape proof cannot establish repetition on the same table. |
| sketch, short | Proved, miss | Six completions versus five on 315. |
| bridge, stride | Proved, rejected | The same fitted facts support a two-price maximum. A single price fails. |
| window, wide | Proved, miss | The four-tick method proves repetition on 7998. On 14247, $153\to452\to943\to1885\to3770$ leaves the eight-bit range. |
| low, low2 | Partial, partial | Verified low-bit returns on 13814 and 40338. Neither gives global credit. |

There are six complete proofs, four rejections, two misses and two partial facts. Several cases repeat the same task on purpose. This ratio has no interpretation as a discovery rate.

The [clock benchmark](../lean/D215Direct.lean) is the argument that required a new Python template in D2.15. [Claude measured](../../claude/review/checks/oel-d216/results-size.txt) 5,001 nodes for its original elaborated body, above the 2,048-node D2.16 input ceiling. D2.17 instead receives [short symbolic instructions](../examples/d2/d217-inputs/clock.json) and Lean builds the kernel terms. The phase lemma applies to any sequence of labels with the given increment rule. The proposer supplies its statement, both branches of induction and a cancellation lemma. The host supplies just the task statement and generic library.

### Windows and partial facts

The [window checker](../lean/D217Window.lean) adapts [the column argument for 14247](../../lean/SmallMachine14247Window.lean) to arbitrary valid tables. It checks all initial prefixes, closure under both bits and a bound on the tail of zeros. Windows of one through four ticks require at most 81 scanner-state lists. For each gap only 7998 of the nine public practice tables passes. [Tests](../tests/test_d217window.py) validate actual input witnesses in the other 32 cases. This says nothing against the [21-tick bound](../../lean/SmallMachine14247Contraction.lean).

The [lock checker](../lean/D217Lock.lean) adapts [the earlier prefix finder](../../claude/review/checks/scanner_locks.py). It checks the two possibilities for the next input bit at every transition and proves that all higher input bits are irrelevant to that low prefix. For any integer starting at 9 modulo 32 on 13814, the low five bits evolve as

$$9 \to 20 \to 27 \to 29 \to 10 \to 23 \to 9.$$

Try 73 in the notebook. It ends this interval at 1,865. Both are 9 modulo 32. On 40338 the corresponding example is $1 \to 2 \to 1$ modulo 4. These facts hold for every higher continuation of the stated residue. They leave open whether other inputs enter that class and how the upper bits behave. The original full proofs also need [entry and persistence arguments](../../lean/SmallMachine13814Termination.lean). The new plans do not reproduce those proofs.

## Run and modify a proof

From `orbit-evolution-lab` use Python 3, Z3 and the pinned Lean 4.29 toolchain.

```sh
p=examples/d2/d217-inputs
python3 -B -S d2.py proofs --task "$p/clock-task.json" --proposal "$p/clock.json"
python3 -B -S d2.py proofs --task "$p/315.json" --proposal "$p/bridge.json"
python3 -B -S d2.py proofs --task "$p/315.json" --proposal "$p/stride.json"
python3 -B -S d2.py proofs --check examples/d2/d217
python3 -B -S d2.py proof-facts --check examples/d2/d217-local.json
python3 -B -S -m unittest discover -s tests -p 'test_d217*.py' -v
WolframKernel -noinit -noprompt -script "$PWD/wolfram/D217ProofsTest.wls"
```

The live result includes a numbered proof diagnostic and Lean's local context when available. The archive retains the first diagnostic line for stable replay. The notebook displays saved data and independently checks the examples. The Python commands perform the Lean replays.

See the [language reference](D217-language.md) for the exact input forms, trust boundary and failure policy.

## Decision

Stop after offline calibration. The lab now accepts a proposed mathematical idea that the proof generator's author did not have to encode as a special rule. To test invention, withhold the intermediate statements, examples and proof strategy from the proposer. Compare against deterministic search, independent retries and feedback alone on matched budgets. Count new ideas separately from coverage and require reuse beyond the original example. The current interface has no model, trial scheduler or reserve sampler.
