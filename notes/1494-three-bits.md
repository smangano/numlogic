# Can three extra bits settle every extension on 1494?

**Open for arbitrary starting widths.** Two extra bits sometimes miss a difference. Three suffice at every padded starting width through 16 by Lean and through 47 by [Claude’s exhaustive computation](../claude/review/checks/three-bits/e3-47.log). Combining the [window argument](1494-windows.md) with the finite checks, a counterexample must have a disagreement beyond the first 36 scanner positions, and its first and last disagreements must span at least 11 positions inclusive.

**Four proposed sufficient conditions are false.** Claude found real input pairs refuting the first-disagreement hypothesis at width 36 and the [three conditions on shared endings](1494-endings.md) at width 45. Lean verifies both examples. Each passes the two-bit test and splits on the third bit.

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

The last line adds $5\cdot2^{16}$ to both original inputs. Two bits also fail **without padding**. In [Claude’s direct replay](../claude/review/checks/three-bits/verify_shape.py), 69,811,519,708 and 112,274,311,184 both have exactly 37 bits. They pass the seven two-bit tests, but appending high input 4 gives 402,171,994 and 204,231,200,099 at tick 40. This second example is a computation outside Lean.

## The exact induction step

For any fixed $k$, the following are equivalent by [sufficient_iff](../lean/SmallMachineExtension1494.lean#L62).

1. At every width, $E_k$ implies agreement through every depth.
2. At every width, $E_k$ implies $E_{k+1}$.

For the nontrivial direction, take the lowest bit $b$ of the higher input and include it in both prefixes. The extended prefixes at width $n+1$ now agree through $k$ bits, using the extra level supplied by statement 2. Repeat this argument on the remaining higher bits. For the question here the local implication is $E_3\Rightarrow E_4$ **at every width**. A check at one width cannot start the induction by itself.

## A sufficient condition on two-bit ties

For a low input $x$, record the scanner states entering the first unread column during ticks $0,\ldots,n-1$, in time order. Use A, B, C for states 0, 1, 2. The [stack identity](../lean/SmallMachineGrowth.lean#L68) shows that this word determines the output at tick $n$ for any common higher input. The fixed final A used in Claude's programs is omitted here.

Through width 35 every observed $E_2$ tie between different **complete** columns first differs as **CB opposite AC**, up to exchange. The width-16 example starts this way. The [Lean implication](../lean/SmallMachineExtension1494.lean#L110-L209) uses a weaker hypothesis that also fails at width 36.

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

Under this hypothesis the parent words agree. The conclusion is stronger than the test asks for. Every common extension gives equal outputs from tick $n$ onward, even before the additional ticks have elapsed.

**What breaks the argument.** At width 36 take 58,654,196,736 and 4,556,333,128. [Claude’s Lean witness](../lean/SmallMachineExtension1494NoShape.lean) shows that the columns agree through two extra bits but first differ at position 18 as **B versus A**. After a common beginning of 17 letters, the differing blocks are BACAC and AAABA, followed by 14 As. At tick 39 high input 4 produces 62,492,896,359 and 57,012,971,136. The hypothesis of `three_sufficient` is therefore false. Refuting the three-bit claim itself would require agreement through three bits and a later split.

The earlier [18-letter example](1494-windows.md#why-the-ending-matters) has the same two differing blocks with another beginning. Its prefixes cannot have a common ending. The width-36 pair shows why the beginning matters.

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
- [Claude’s extended replay](../claude/review/checks/three-bits/README.md) reaches width 47 with 34,292,645 distinct columns there, all distinguished through three bits. Across the widths through 47, the [log](../claude/review/checks/three-bits/e3-47.log) records 154 two-bit ties between distinct columns. All split on high input 4 or 5. The first-disagreement condition fails for 91 of the 154, including the four [ties with a shared B](1494-endings.md#the-width-45-counterexample). The counts are external to Lean.
- [Lean replay](../lean/SmallMachineExtension1494Finite.lean) independently constructs a covering list from the encoded scanner and proves that every input has its column in that list. It combines the outputs for the empty extension, 1, 10, 11 and 101 into one number per column. Equal answers imply equal numbers. The kernel checks that the numbers are distinct at each width from 0 through 16. There is no assumption that the combination is injective in general. This finite proof does not use the shape hypothesis.

From the repository root, run

```sh
python3 -B experiments/SmallMachine1494Extensions.py
python3 -B claude/review/checks/three-bits/verify_shape.py
lake build --wfail SmallMachineExtension1494NoShape
lake env leanchecker SmallMachineExtension1494 SmallMachineExtension1494NoShape
```

The additional kernel replay took 302 seconds on the Mac Studio and used over 40 GiB of memory. It is in the slow library. To build just this proof, run

```sh
lake build --wfail SmallMachineExtension1494Finite
```

The finite proof uses `decide +kernel`. The axiom report for `three_through_sixteen` lists only `propext` and `Quot.sound`. The conditional theorem `three_sufficient` also uses `Classical.choice`. The shape requirement is an explicit argument to that theorem. The refutation `claude_hypothesis_false` uses only `propext` and `Quot.sound`.
