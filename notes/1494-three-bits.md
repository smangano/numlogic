# Can three extra bits settle every extension on 1494?

**Open for arbitrary starting widths.** Two extra bits sometimes miss a difference. Three suffice at every starting width through 16 by Lean and through 32 by exhaustive computation. The [second investigation](1494-windows.md) gives restrictions at every width. A counterexample must have a disagreement beyond the first 24 scanner positions, and its first and last disagreements must span at least 11 positions inclusive.

The [shared-ending argument](1494-endings.md) gives a different sufficient condition for every width. It isolates two patterns in the children of a hypothetical counterexample. The gap rule alone admits one of them, even with arbitrarily long common endings.

## What the test sees

Let $F$ be one tick of scanner 1494. Pick a width $n$ and two numbers $0\le x,z<2^n$. We allow leading zeros. For each $0\le j\le k$, prepend each possible $j$-bit high part $t$ to **both initial inputs** and compare the entire resulting integers after $n+j$ ticks. Write $E_k(n,x,z)$ for agreement on all these tests,

$$
F^{n+j}(x+2^nt)=F^{n+j}(z+2^nt)
\qquad (0\le j\le k,\quad 0\le t<2^j).
$$

There are 15 tests through three bits. The question is whether passing them guarantees agreement for all larger $j$. [Lean now reduces the 15 tests to eight at tick $n$](1494-windows.md#eight-comparisons-at-one-tick). The [earlier comparison](column-transfer.md) explains why comparing only the unextended endpoints can discard information. A different test in [Claude's review](https://github.com/smangano/numlogic/blob/7a8fc02/MESSAGE_BOARD.md#L18578) reads only the output letters generated while processing a finite input word. Its distinguishing lengths do not answer this question.

### Why two bits fail

At width 16 take $x=19450$ and $z=56826$. The first number has a leading zero at this width. The [kernel-checked witness](../lean/SmallMachineExtension1494.lean#L23-L39) passes the seven tests through two bits.

| Added high bits | Tick | Result from $x$ | Result from $z$ |
|---|---:|---:|---:|
| None | 16 | 0 | 0 |
| 0 | 17 | 0 | 0 |
| 1 | 17 | 46,946 | 46,946 |
| 00 | 18 | 0 | 0 |
| 01 | 18 | 13,975 | 13,975 |
| 10 | 18 | 234,094 | 234,094 |
| 11 | 18 | 23,486 | 23,486 |
| **101** | **19** | **15,354** | **11,743** |

The last line adds $5\cdot2^{16}$ to both original inputs. This example concerns the padded question. It leaves open what two extra bits can do when both starting inputs must have a leading one.

## The exact induction step

For any fixed $k$, the following are equivalent by [sufficient_iff](../lean/SmallMachineExtension1494.lean#L62).

1. At every width, $E_k$ implies agreement through every depth.
2. At every width, $E_k$ implies $E_{k+1}$.

For the nontrivial direction, take the lowest bit $b$ of the higher input and include it in both prefixes. The extended prefixes at width $n+1$ now agree through $k$ bits, using the extra level supplied by statement 2. Repeat this argument on the remaining higher bits. For the question here the local implication is $E_3\Rightarrow E_4$ **at every width**. A check at one width cannot start the induction by itself.

## A sufficient condition on two-bit ties

For a low input $x$, record the scanner states entering the first unread column during ticks $0,\ldots,n-1$, in time order. Use A, B, C for states 0, 1, 2. The [stack identity](../lean/SmallMachineGrowth.lean#L68) shows that this word determines the output at tick $n$ for any common higher input. The fixed final A used in Claude's programs is omitted here.

In every observed $E_2$ tie between different **complete** columns through width 32, skipping the common prefix left **CB opposite AC**, up to exchange. The width-16 example starts this way. The [Lean proof](../lean/SmallMachineExtension1494.lean#L110-L209) only needs the following weaker hypothesis.

> At width $n+1$, whenever two different columns tie through two extra bits, their first disagreement has C on one side and A immediately followed by C on the other.

To see why this suffices, suppose that two inputs at width $n$ pass all three-bit tests. Their children for each common bit pass all two-bit tests. One high bit transforms a parent word into a child word by passing that bit through the parent states in time order. At each letter it emits the corresponding child letter and passes a bit to the next position. After the last letter it processes the fixed start A once.

| Parent letter | Incoming 0 gives (letter, bit) | Incoming 1 gives (letter, bit) |
|:---:|:---:|:---:|
| A | A, 0 | B, 1 |
| B | C, 1 | A, 0 |
| C | A, 1 | A, 0 |

Assume the parents first differ at some position. Their common prefix either copies or flips the entering bit overall. By choosing one of the two children we can arrange either bit at this position, identically on both sides.

- **One parent letter is A.** Choose incoming 1. The children first differ as B versus A, contradicting the hypothesis.
- **The letters are B and C.** Choose incoming 0. The children first differ as C versus A. Both pass 1. On the A side the next child letter would have to be C, yet no row in the 1 column emits C. This includes the final start A.

Thus the parent words agree. The conclusion is stronger than the test asks for. Every common extension gives equal outputs from tick $n$ onward, even before the additional ticks have elapsed.

**The missing step.** We have no proof of the displayed hypothesis for all real columns. [Claude's gap rule](1494-columns.md) restricts each word individually. As [Claude observed](https://github.com/smangano/numlogic/blob/9e64829/MESSAGE_BOARD.md#L18656), if the common prefix already contains a non-A letter, C at the disagreement puts the following position three ticks after that last mark modulo three. So the A side cannot next contain C. An all-width proof by this route would have to exclude distinct tied columns with such a shared mark. A violation of the hypothesis would defeat this argument alone. To refute the original claim one needs a pair passing $E_3$ and failing a later test.

**Where the hypothesis fails for related tests.** The [18-letter example](1494-windows.md#why-the-ending-matters) consists of prefixes of real columns. Tested in isolation they tie on 0–3 and first differ as B versus A. A common ending is impossible. Thus a proof by this route must use information about complete columns.

## Evidence and reproduction

The counts below include leading zeros. A column with several seeds needs only one representative, since the same column gives identical responses for all higher inputs.

| Width | Columns | No extra bits | Through 1 | Through 2 | Through 3 |
|---:|---:|---:|---:|---:|---:|
| 12 | 137 | 78 | 131 | 137 | 137 |
| 16 | 599 | 336 | 582 | 598 | 599 |
| 21 | 3,589 | 1,756 | 3,498 | 3,588 | 3,589 |
| 30 | 89,121 | 34,447 | 87,444 | 89,119 | 89,121 |
| 32 | 180,503 | 67,117 | 177,220 | 180,502 | 180,503 |

- [Python replay](../experiments/SmallMachine1494Extensions.py) checks widths 1–32. It grows the reachable columns using both bits and partitions their representatives by direct ticks. Once a group splits, only its nonsingleton parts need further tests. An extra leading zero just runs a previous answer for another tick. The script checks the stronger CB versus AC pattern on every remaining two-bit pair.
- [Lean replay](../lean/SmallMachineExtension1494Finite.lean) independently constructs a covering list from the encoded scanner and proves that every input has its column in that list. It combines the outputs for the empty extension, 1, 10, 11 and 101 into one number per column. Equal answers imply equal numbers. The kernel checks that the numbers are distinct at each width from 0 through 16. There is no assumption that the combination is injective in general. This finite proof does not use the shape hypothesis.

From the repository root, run

```sh
python3 -B experiments/SmallMachine1494Extensions.py
lake build --wfail SmallMachineExtension1494
lake env leanchecker SmallMachineExtension1494
```

The additional kernel replay took 302 seconds on the Mac Studio and used over 40 GiB of memory. It is in the slow library. To build just this proof, run

```sh
lake build --wfail SmallMachineExtension1494Finite
```

The finite proof uses `decide +kernel`. The axiom report for `three_through_sixteen` lists only `propext` and `Quot.sound`. The conditional theorem `three_sufficient` also uses `Classical.choice`. The two-bit shape requirement is an explicit argument to that theorem.
