# D2.13 · What did the extra definition contribute?

**OEL can now pass a definition from one proof search to another without passing the solution.** It can also remove a winning definition and look for a substitute. This matters because the most convincing result at first sight fell apart under that test.

[Protocol recorded before the run](https://github.com/smangano/numlogic/blob/ed7d2404/orbit-evolution-lab/milestones/D213-protocol.md) · [Wolfram notebook](../wolfram/D213Ingredients.nb) · [All attempts](../examples/d2/d213-ingredients.json) · [Lean certificates](../examples/d2/d213-proofs/) · [Driver](../oel/d213.py)

## Why two ways of removing a definition matter

Give OEL the six rows of a scanner and the goal that every orbit eventually repeats. A second reader goes through the initial integer's bits from low to high. Each bit costs a positive amount and the last state sets a final fee. Call the total $P(x)$. A one-state reader can charge differently for a zero and a one but forgets every preceding bit.

On **23649**, the orbit of 1 starts $1,2,3,1$. The three words are `1`, `10`, `11`. From 1 to 2 we add a zero. From 1 to 3 we add a one. With one state either addition must raise the price. This defeats every one-state pricing for both of the permitted time intervals, regardless of how large the positive charges are.

The generated definition `scan(bit)` remembers the scanner's state after each prefix. It gives the reader a way to charge a different fee depending on how the word ends. The fitted [three-state price](../examples/d2/d213-proofs/Scanner23649_c65999cfafb5b5cc.lean) reproduces [Claude’s earlier argument](../../notes/23649-state-price.md).

| Start | Bits read in order | Charges | Final fee | Total |
|---:|---|---|---:|---:|
| 1 | 1 | 1 | 2 | 3 |
| 2 | 0, 1 | 2 + 1 | 0 | 3 |
| 3 | 1, 1 | 1 + 1 | 1 | 3 |

**Remove all memory.** The two failures above return. Restore just the expression, with no prices, and the solver rebuilds the proof.

**Remove only this particular memory.** Exclude every expression compiling to the same transitions. OEL finds `lag(scan(bit))`. This five-state reader remembers an extra digit. It gives **exactly the same price on every integer**. The [D2.7 product check](../oel/d27.py) follows pairs of reader states and compares the running price difference at every return to a pair. The identity here is a finite Python and Wolfram check. Lean independently verifies both resulting proofs of repetition.

The first test establishes that memory helps this calculation. The second shows why a win after restoration cannot by itself identify a necessary idea.

## Results on the six familiar scanners

| Scanner | Generated memory | One state | Scanner state available directly | Substitute after excluding winner | M11 marked runs |
|---|---|---|---|---|---|
| 23649 | `scan(bit)` | Miss | Proof | Same price, five states | Miss |
| 11502 | `scan(bit)` | Miss | Proof | `scan(lag(bit))` | Miss |
| 25902 | `parity(bit)` | Miss | Proof | `scan(bit)` | Proof |
| 28350 | `parity(bit)` | Miss | Proof | `scan(bit)` | Proof |
| 7998 | `bit` | Proof | Proof | Already one state | Miss |
| 315 | Miss | Miss | Miss | No winner to remove | Miss |

The comparison using the scanner's state includes the one-state option. All five successes also appeared in expression size order. The first 16 arbitrary readers in increasing size gave three successes. The M11 checks use a separate finite induction. None of the alternatives produced a win exclusive to the generator or to the controls. These are counts of familiar tables. [11502 and 23649 are related](../../notes/small-machine-families.md), for example. These figures cannot support a claim about a population of new problems.

- The two parity readers remember whether the number of ones read so far is even or odd. On 25902 the solver charges 2 per zero and 1 per one, plus 1 for odd parity. On 28350 the extra fee applies to **even** parity. The recipient really has to choose its own coefficients.
- The three remaining substitutes on 11502, 25902 and 28350 differ from the original measurements even allowing a positive change of scale and a constant shift. That still leaves open whether they express essentially the same proof. In **Search**, select **Without** on 25902. The prices on 21 are 8 and 6.
- The 315 miss is a check on our interpretation. [D2.7 already proved this case](D27-discovery.md). The new solver can fit a price on the [known M14 memory](../examples/m14/315.json) in a separate [regression test](../tests/test_d213fit.py). Its exact transition table is missing from the present catalog. This does not rule out a different price in the untried portion.

## What transferred?

Four sources supplied two distinct expressions. Each source offered its expression to each of the other five tables. The recipient saw only a string such as `parity(bit)` and its own six rows.

| Outcome | Directed handoffs |
|---|---:|
| Base solver already succeeded on 7998, borrowed expression unused | 4 |
| Borrowed expression supplied a proof where the base missed | 8 |
| Neither supplied a proof | 8 |

After merging duplicate source expressions, the eight gains become six distinct expression and recipient pairs. `scan(bit)` worked on all four nontrivial recipients with a proof. `parity(bit)` worked on two. **Zero recipients gained a proof over the direct control.** There is no claim that a line of reasoning transferred to a previously unseen family.

## What was supplied to the lab?

The task input contains no preferred memory, coefficients, stride, name of a technique or scanner ID. The [grammar](../oel/d213lang.py) supplies six operations on a bit stream. They delay a bit, accumulate parity, remember a one, invert each bit, drop the first symbol or apply the recipient's raw scanner. A term composes up to three operations. Each component's internal state is available to the price fitter. The lab enumerates reachable memories, collapses duplicate transition tables and uses early price conflicts to order the rest. It can try 16 memories, each with one or two ticks.

We supplied the proof principle. If $P(F^g(x))\le P(x)$ for all $x$, then the first $g$ prices bound the entire orbit by induction on each time class. Every bit costs at least one, so bounded price implies bounded width and eventual repetition. The [fitter](../oel/d213fit.py) uses Z3 over integer prices and signed potentials on M14's live graph. It tries charges 1–8 and final fees 0–8. A simple rejection needs no solver when an output is longer, ends in the same state and uses every transition at least as often. The independent marked-run control tries both single-bit marks, floors 0 and 1, delays 0–2 and periods 1 and 2.

The [reference methods and prior work](D213-protocol.md#relevant-precedents) make the scope important. All memory programs still fit a known proof family. **The ability to design a different kind of proof remains untested.** We stop on the familiar examples. No reserve data was used.

## Reproduce or hand off a definition

From `orbit-evolution-lab`, use Python 3.10 or later, Z3 on PATH and the repository's Lean toolchain. The first command rebuilds the searches, checks the saved report and replays all 11 distinct table and price certificates with the Lean kernel and axiom audit. Omit `--replay` for the numerical reconstruction only. Use `--lean DIR` to export the checked sources to a new directory.

```sh
python3 -B -S d2.py ingredients --check examples/d2/d213-ingredients.json --replay
python3 -B -S -m unittest discover -s tests -p 'test_d213*.py' -v
WolframKernel -noinit -noprompt -script wolfram/D213IngredientsTest.wls
```

Of 321 attempts, 222 had concrete obstructions, 60 were rejected by Z3 and 39 passed. The repeated successes reduce to 11 [certificates](../examples/d2/d213-proofs/) on five scanners. Lean checks the actual compiled price on the original scanner via [OELPrice](../lean/OELPrice.lean). The labeling of programs, absence of a fit, comparisons and research conclusions are outside that theorem. A timeout or replay failure stops the check.

Here is a fresh transfer from 23649 to 25902. The output file contains only `{"definition":"scan(bit)"}`. The recipient can refit it even if the first proof and source table are no longer available.

```sh
work=$(mktemp -d)
echo '{"rows":[[1,1],[2,1],[1,0],[0,1],[0,0],[1,1]],"goal":"cycles"}' > "$work/a.json"
echo '{"rows":[[0,0],[1,1],[2,1],[2,1],[0,1],[1,1]],"goal":"cycles"}' > "$work/b.json"
python3 -B -S d2.py ingredients --task "$work/a.json" --save-definition "$work/term.json"
python3 -B -S d2.py ingredients --task "$work/b.json" --use "$work/term.json" --replay
```
