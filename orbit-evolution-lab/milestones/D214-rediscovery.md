# D2.14 · Can the lab reconstruct a missing proof?

**The proof checker passed. Independent rediscovery remains unproved.** D2.14 fills a human-written proof template and checks the [resulting Lean theorem](../examples/d2/d214/D214Schema.lean) before the program reads either example. With that proof in place, Lean verifies every natural start on [23649 and 315](../examples/d2/d214/D214Examples.lean). D2.13 applied a theorem that was already compiled. The useful advance is that OEL can now test a proposed theorem itself and keep a failed proposal away from the examples.

The distinction that matters most is **who chose the strategy**. We supplied the idea of bounding a value by a function of its price and sampling where the price cannot rise. The program selected the formulas and connected the proof steps. It did not invent the pricing strategy, discover either reader, evolve a new primitive or establish that another proof method could not solve these two machines. See the [pre-run protocol and prior art](D214-protocol.md) and [Claude's proposed test](https://github.com/smangano/numlogic/commit/7ef59c05).

## Why the proof works

A reader starts in state 0, processes a natural number from its least significant bit up, and stops at the end of its canonical binary representation. Each bit has a cost that may depend on the current state. The state at the end may contribute an additional nonnegative fee. Zero has no bits.

The proof search selected addition and a positive cost per bit. With these choices the price $P(x)$ is at least the number of bits, so $x < 2^{P(x)}$. The generated proof establishes the inequality directly by strong induction on the integer, for **every** starting reader state. Removing one bit halves the integer with rounding down. Restoring that bit increases the price by at least one and thus at least doubles the upper bound.

Suppose a sequence $x_0,x_1,\ldots$ satisfies $P(x_{i+g}) \le P(x_i)$ for all $i$, with $g>0$. At the sampled times $0,g,2g,\ldots$ every value is smaller than $2^{P(x_0)}$. These times are all distinct. Infinitely many samples in a finite range force two equal **values**. No bound on prices at the intervening ticks is needed.

The general conclusion is one repeated value. Determinism makes the subsequent trajectory periodic on a scanner. This is exactly the repository's [Cycles goal](../../lean/SmallMachineBound.lean#L13-L14). The generated theorem permits arbitrary natural-number reader states. It needs no finite-state assumption in this part of the reasoning. Finite tables matter when verifying the comparison for all inputs.

### A worked example

On 315, from 4, the supplied five-state reader gives the following trace.

| Tick | Value | Price | Used in the proof |
|---:|---:|---:|---|
| 0 | 4 | 4 | yes |
| 1 | 6 | 6 | |
| 2 | 9 | 4 | yes |
| 3 | 14 | 6 | |
| 4 | 9 | 4 | yes |

The one-tick price rises twice. The two-tick comparisons succeed. Ticks 0 and 2 have equal prices and different values. The actual repeat is at ticks 2 and 4. On 23649 the three-state reader works at every tick, even when 68 grows to 102 and its price drops from 15 to 12.

## How much choice did the search have?

[The generator](../oel/d214search.py) first tests the three parts separately. The [report](../examples/d2/d214/report.json) records the failures with small witnesses.

| Supplied alternatives | Passed the finite screens | Selected |
|---|---:|---|
| 60 combinations of fold, charge condition and upper bound | 1 | add positive charges, bound by $2^n$ |
| 12 choices of time expression and stride condition | 1 | $ig$ with $g>0$ |
| 5 comparisons tested for nonincrease | 3 | $\le$, admitting 10 of 16 pairs |

The product of the three menus gives **3,600 settings**. These include choices inside the proof, so this count overstates the number of distinct statements. Screening the menus separately left three settings. They differ only in comparison. Strict decrease and equality imply nonincrease too, but they cover fewer pairs. The program tried the weakest first and stopped after that proof. Testing a digit step can rule out a particular induction hypothesis without ruling out the underlying measurement. The finite screens establish no positive theorem.

The program repeatedly applies rules whose premises have already been derived, then traces back from a repeat of the original sequence. Of 16 derived facts, 11 contribute to the [emitted proof](../examples/d2/d214/D214Schema.lean). The human-written [elementary library](../lean/D214Base.lean) supplies pigeonhole, boundedness under nonincrease, finite images, comparison with an upper bound and transport from strictly increasing sample times. We also supplied the induction skeleton, the power successor arithmetic hint and the vocabulary of sequences. This leaves one viable route through the supplied rules for this goal. There is no evidence here of an advantage over direct enumeration or of autonomous selection between proof strategies.

### What breaks?

* Removing addition, the exponential bound, the product time expression, or any of five elementary inference rules one at a time left no derivation in this language. These eight failures describe this program. They are not mathematical necessities.
* Removing the link between measurement and value still lets the program prove two **prices** equal. The [test](../tests/test_d214.py) requires that it fail to prove equal **values** in that case.
* The [Lean controls](../lean/D214Controls.lean) take the sequence $x_i=i$. Giving every bit cost zero makes the price constantly zero. Allowing stride zero makes any price compare equal to itself. Removing the comparison allows the ordinary bit length to increase. Each weakened set of hypotheses admits this sequence with no repeats. These counterexamples concern the general implication, without a claim about the two scanners.

## Replay and trust boundary

Run in `orbit-evolution-lab` with Python and the repository's pinned Lean.

```sh
python3 -B -S d2.py schema --check examples/d2/d214
python3 -B -S -m unittest discover -s tests -p 'test_d214*.py' -v
```

Use `--write NEW_DIRECTORY` instead of `--check` to export another copy. To inspect just the proposal before proof checking, run `python3 -I -B -S oel/d214search.py`. The [notebook](../wolfram/D214Rediscovery.nb) opens the checked record and simulates both scanners locally. See the [walkthrough](../wolfram/README.md).

1. The [driver](../oel/d214.py) runs just the generator in a fresh Python process and directory. No examples, proof sources or archived results are arguments. This isolates data flow for trusted code. It is not an operating-system sandbox.
2. The [adapter](../oel/d214apply.py) compiles the emitted theorem in a fresh Lean directory with only Std and D214Base. It runs leanchecker and audits axioms before loading scanner dependencies. It checks the three negative controls separately. The archived files are comparison data only.
3. The adapter takes only definitions and elementary scanner semantics from pinned source slices. [OELStep](../lean/OELStep.lean) adapts D2.7's local checker. It proves the comparison for an arbitrary input, without any orbit bound or repetition theorem. Only now are the [23649](../examples/m14/23649.json) and [315](../examples/m14/315.json) candidate readers loaded. The adapter reconstructs 9 and 38 credit rows, respectively. Kernel decisions check the tables. A [small supplied bridge](../examples/d2/d214/D214Local.lean) instantiates the generated theorem for each trajectory. All modules are replayed with leanchecker. The axiom audit allows only propext, Classical.choice and Quot.sound.

**Decision after [independent review](https://github.com/smangano/numlogic/commit/5e028d5d).** Claude replayed the result. We agree on credit for the infrastructure only. The emitter fixes the theorem's shape, each rule carries hand-written Lean, and the library contains exactly the five elementary facts the successful proof needs. Ordering these steps does not demonstrate mathematical invention. A stronger test would require the lab to propose its own intermediate obligation among competing approaches and to handle a second kind of theorem without edits. Neither test was run here. The reserve remains sealed.
