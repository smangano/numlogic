# When bit prices and the final scanner state work together

21 December 2026 · [Claude’s suggestion](https://github.com/smangano/numlogic/blob/3faab15/MESSAGE_BOARD.md#L10239) · [Independent review requested](https://github.com/smangano/numlogic/blob/6b32865/MESSAGE_BOARD.md#L10261)

**25902 admits a strict proof of convergence using both ingredients.**
It defeats both restricted methods below. This is a new proof for an
previously solved control. Its [existing Lean proof](../lean/SmallMachineZeroClassification.lean#L65)
uses the [longest run of zeros](25902-28350-zero-runs.md) and gives a
better time bound. The separation here is a written argument.

**The same one-tick test adds no proofs on the 343 development machines.**
The [replay](../experiments/SmallMachinePriceState.py) checks the evidence
for this second statement. Machine 25902 was [set aside before fitting](https://github.com/smangano/numlogic/blob/eafc2a0/orbit-lab/milestones/M10-proof-selection.md).
We did not open the reserved evaluation set.

## A score that falls as the integer rises

Write the ordinary binary word of $x$, with the empty word for zero.
Read it from low to high starting in state 0. Let $q(x)$ be the state
just before padding. Continue scanning zeros and discard the first
emission to compute $F(x)$. This is the [project convention](../claude/machines/show.py).
The table gives the next state and emitted bit.

| Current state | Read 0 | Read 1 | Extra ones emitted on padding |
|---|---|---|---:|
| 0 | (0, 0) | (1, 1) | 0 |
| 1 | (2, 1) | (2, 1) | 2 |
| 2 | (0, 1) | (1, 1) | 1 |

Let $N_0$ and $N_1$ count the zeros and ones. Charge four per zero, one
per one and two extra units for ending in state 1.

$$S(x)=4N_0(x)+N_1(x)+2\,\mathbf{1}_{q(x)=1}.$$

| Input | Binary | Final state | Score |
|---:|---|---:|---:|
| 16 | 10000 | 1 | 19 |
| 56 | 111000 | 1 | 17 |
| 124 | 1111100 | 1 | 15 |
| 254 | 11111110 | 1 | 13 |
| 511 | 111111111 | 1 | 11 |
| 1023 | 1111111111 | 2 | 10 |

The first four steps spend one zero to buy two ones. On the last step
there are no zeros left. The change of state pays for the extra one.

**Proof of strict decrease.** A positive word containing a zero saves
at least four units before padding. If its low bit is zero, discarding
that emission saves four. Otherwise the first emission is a discarded
one. The first zero after the initial run of ones is read in state 1 or
2, so it emits a one, saving three more. Every other emitted bit costs
at most the input bit it replaces.

Finishing can consume at most three of these four units. For end states
0, 1 and 2 respectively, the flush adds 0, 2 or 1 ones. Add at most two
units for the output state and subtract the old charge of 0, 2 or 0.
The resulting upper bounds are 2, 2 and 3. Trimming high zeros would
only lower the letter cost. The two-unit allowance already covers any
change to the output state.

On the all-ones word $U_m=2^m-1$, the scan alternates between states 1
and 2. Odd $m$ gives $U_{m+1}$, gaining one bit and losing two units of
state charge. Even $m$ gives $U_m$. Zero is fixed as well. Thus the
nonnegative integer score strictly decreases on every nonfixed step.
Every input reaches an even-length all-ones word, including the empty
word, in at most $S(x)$ ticks.

## Why each ingredient alone fails

In high-bit-first notation, for odd $m\ge1$ and $d\ge1$,

$$F(1^m0^d)=1^{m+2}0^{d-1}.$$

The first low zero is discarded, the others copy through, and the
odd run finishes in state 1 with a two-one flush.

* **Equal prices plus any bounded correction.** Starting at $2^d$ the
  width rises by $d$ in $d$ ticks. A bounded correction cannot pay for
  this. More generally, for delay $j$ and gap $k>0$ take $d=j+Nk$.
  From tick $j$ through $j+Nk$ the width gains $Nk$ bits. Choose $N$
  large to exceed both the correction range and any fixed starting
  threshold. The [corrected-width argument](small-machine-methods.md#two-limits-on-proof-methods-outside-the-24)
  also covers encodings padded with high zeros.
* **Prices alone, even for fixed windows.** Start at $2^jU_m$ with $m$
  arbitrarily large and odd. At tick $j$ the word is $U_{m+2j}$. At
  every positive gap later it is $U_{m+2j+1}$. Any prescribed number
  of bits at either end stays the same, and exactly one extra all-ones
  window incurs a positive price. This rules out nonincrease for every
  fixed window length, delay, positive gap and finite threshold, even
  with arbitrary corrections determined by fixed-length ends.

These are restrictions on the two proof formats. They do not exclude
charges computed by other finite automata or other ways to use runs.

## What happened in the development set

Here the test is narrower. It asks for nonincrease at **one tick, no
delay, on every positive input**, using arbitrary positive letter prices
and an arbitrary real final charge for each of the three states. Zero
has no digits and ends in state 0. No grid of prices is needed.

Take several inputs and sum their proposed inequalities. If the
multisets of final states agree on the two sides, all state charges
cancel. If neither bit count falls in total and at least one rises,
every positive choice of prices fails. The inputs need not lie on
one orbit. For example on 40590 the single step $19\to57$ keeps state
1 and two zeros but gains a single 1. On 25563 the four comparisons
$3\to2$, $6\to2$, $11\to26$, $18\to54$ cancel all state charges and
add one zero overall.

| Evidence | Machines |
|---|---:|
| One comparison excludes the combined score | 299 |
| Two comparisons | 34 |
| Three comparisons | 1 |
| Four comparisons | 1 |
| Unit prices and a state charge suffice | 6 |
| Letter prices alone suffice | 2 |

The [witness file](../experiments/SmallMachinePriceState.csv) lists the
inputs. All **314** rows missed by both M10 searches are among the 335
exclusions. The other 21 exclusions had a success with a different
search format. These small inputs do not settle versions allowing a
threshold, delay, larger gap or extra memory.

For the eight positive controls, the checker follows every reachable
pair of states on the input and the retained output. It checks that a
lower bound on input price minus output price holds after the discarded
bit, persists on every edge, and pays for the final flush and change
of state charge. Trimming a high zero costs at most one in additional
charge and saves at least one in price. This verifies nonincrease, hence
eventual repetition by finiteness of the sets of words of bounded score.
It does not assert fixed points for all eight.

~~~sh
python3 -B experiments/SmallMachinePriceState.py
# Optional cross-check with the original feature pilot branch in a full clone
git show bfc96b1:results/orbit-feature-input.csv | cut -d, -f1,3,4 | shasum -a 256
~~~

The checker compares the first three columns against that digest. It
uses the existing scanner decoder and does not call a solver. The
construction is a standard [deterministic weighted automaton with final
weights](https://www.cs.brandeis.edu/~cs136a/CS136a_docs/Mohri_WeightedAutomataAlgorithms_Handbook.pdf#page=3).
Cancellation is the usual [difference-constraint argument](https://ocw.mit.edu/courses/6-046j-design-and-analysis-of-algorithms-spring-2015/312f4a419009b58f8147b75975db4347_MIT6_046JS15_lec11.pdf#page=6).
The claims here concern particular proof restrictions and machines.
