# How much of a merger can two extra bits reveal on 20358?

**One bit first fails at padded width 5. Two bits first fail at padded width 31.** [Claude found the second counterexample](../claude/review/checks/three-bits/README.md) after our original computation stopped at 28. Lean verifies both failures, minimality of width 5 and two-bit sufficiency through width 8. The [exhaustive search](../experiments/SmallMachine20358.cpp) establishes minimality of width 31. Three-bit sufficiency at arbitrary widths and the existence of an escaping orbit remain open.

## What is being tested?

Take two low parts $x,z<2^n$, allowing leading zeros. Append the **same** higher bits to each input and compare their **whole** integer outputs. With $F$ the tick of 20358, the test through $k$ bits asks for

$$
F^{n+j}(x+2^n t)=F^{n+j}(z+2^n t)
\quad (0\le j\le k,\quad 0\le t<2^j).
$$

If this holds, can we safely keep just one low part for every possible continuation? For $k=2$ there are seven comparisons, including the original one.

For example, take $n=5$, $x=2$ and $z=6$. The first three comparisons tie.

| Added bits, written high bit first | Initial inputs | Tick | Outputs |
|---|---|---:|---|
| None | 2, 6 | 5 | 18, 18 |
| 0 | 2, 6 | 6 | 27, 27 |
| 1 | 34, 38 | 6 | 432, 432 |
| 10 | 66, 70 | 7 | **444, 581** |

[Lean verifies](../lean/SmallMachine20358Finite.lean) this failure and that no smaller padded width can fail the one-bit test.

### The two-bit counterexample

At width 31 take $x=892699114$ and $z=883895563$. Both are padded. All seven comparisons through two bits agree. Prepend **101** to both 31-bit words, adding $5\cdot2^{31}$ to each number. After 34 ticks the outputs are **3,677,043,936,995** and **1,275,460,566,637**. [Claude’s kernel proof](../lean/SmallMachine20358NoTwo.lean) also verifies that the obstruction below occurs at child width 32 at every precision. The [direct replay](../claude/review/checks/three-bits/verify_20358.py) also finds a split on 111.

## Four readings at a single time

Define $R_x(t)=F^n(x+2^n t)$ at fixed width $n$. The [column identity](../lean/SmallMachineGrowth.lean) writes $R_x$ as a sequence of $n$ scans applied to $t$. The column word lists their starting states in time order. We omit the fresh start state of the next tick. For the example above the words are AACAB and ACBBB.

Each scan reads low bits first, continues into trailing zeros and keeps all its output bits. The tick starts in A and drops the first output bit. The entries below give the next state and the output bit.

| State | Read 0 | Read 1 |
|---|---|---|
| A | A, 0 | B, 1 |
| B | A, 1 | C, 0 |
| C | B, 1 | B, 0 |

The [general Lean lemma](../lean/SmallMachine20358Cut.lean) applies to every such scanner that flushes on zeros and in each state copies or flips the incoming bit. The test through $k$ bits is equivalent to

$$
R_x(t)=R_z(t)\qquad (0\le t<2^k).
$$

Why can we undo the extra ticks? Each unshifted scan preserves the position of the first differing bit. So does a column. If the responses already agree for the low $j-1$ bits of $t$, then adding a high bit either leaves bit $j-1$ of both answers unchanged or flips it in both. The answers therefore agree modulo $2^j$. On inputs with those same low $j$ bits, $j$ ticks are injective because the remaining high parts go through the same injective column. Equality after those ticks now implies equality before them. Induction gives the claim. The reverse implication just runs the extra ticks.

Thus the four readings $R_x(0),\ldots,R_x(3)$ are enough to perform the seven comparisons. For **all** higher inputs to agree is exactly equality of the response functions. Identical columns guarantee this. A collision between distinct columns would still need a later split to refute the conjecture.

## Why the actual inputs matter

* **Too few readings.** Through width 8 even the pair of readings 2 and 3 identifies the column. At width 9, inputs 184 and 456 both give 9,479 and 14,274 on those readings. Reading 0 gives 865 and 3,529. [Lean checks this example](../lean/SmallMachine20358Finite.lean).
* **Too many candidate words.** BABBABBA and BABBBBCC give the same four readings $(299,7018,6969,1196)$ and disagree on 4, giving 4,751 and 4,775. But C leaves a zero in the cell, so the next letter cannot be C. The second word can never occur even inside an actual column. [Lean checks the tie, split and exclusion](../lean/SmallMachine20358Words.lean).

## A constraint from the opposite choice of bit

Suppose two distinct real columns pass the full two-bit test. The following [necessary condition](../lean/SmallMachine20358Sibling.lean) holds at **every** starting width.

1. Remove the longest common ending of the two columns. Its scans are injective, so the remaining prefixes still agree on 0, 1, 2, 3. The prefixes end in different letters.
2. Send a bit through each prefix. For the same input bit the outgoing bits match, by agreement on the low output bit. Choose the input $b$ that leaves **zero** at this cut. It exists since each state copies or flips.
3. For that outgoing zero the last scanner state changes by the permutation $A\to A$, $B\to C$, $C\to B$. The difference survives in the new letters. The common ending then receives the same bit on both sides, as does the new scan. Thus in the two real children at width $n+1$, removing their longest common ending locates exactly the same cut. These children must tie through one extra bit.
4. Work backwards from this child pair. Neither trimmed prefix may end in CBB. Sending CBB and finishing with zero requires the preceding column to have supplied BCC, which is impossible. More generally, reconstruct all possible parent prefixes that avoid CC and CBA and use the same $b$ on both sides. These restrictions allow extra histories.
5. For each reconstruction send $1-b$ through the parents instead. The two new prefixes must agree on readings 0 and 1. Indeed, feeding the first bit $d$ through a word $P$ leaves a bit $o$ and a new word $U$. The scan response obeys $S_P(d+2t)=o+2S_U(t)$. Apply it to both parents with $d=1-b$ and $t=0,1$.

In the width-5 example removing the common B gives AACA and ACBB. The second ends in CBB, so the one-bit tie cannot be the zero-output child required by a two-bit tie one level earlier.

Even a disagreement in the lowest $m$ bits at step 5 excludes the reconstruction. The Lean theorem `sufficient_of_exclusion` allows $m$ to depend on the width. Its hypothesis is false. Claude’s theorem `claude_obstruction32` gives a surviving pair at child width 32 for **every** precision.

## Finite results

Each row starts from all $2^n$ padded inputs. Columns are generated by appending each bit to each distinct shorter column. Equal columns have identical successors under both choices, so retaining a single representative is exact. The program sorts whole integers. $E_k$ counts the distinct test answers through $k$ bits.

| Width | Columns | $E_0$ | $E_1$ | $E_2$ |
|---:|---:|---:|---:|---:|
| 5 | 21 | 15 | 20 | 21 |
| 8 | 102 | 58 | 100 | 102 |
| 12 | 796 | 456 | 776 | 796 |
| 16 | 6,306 | 3,311 | 6,155 | 6,306 |
| 24 | 397,305 | 185,078 | 387,431 | 397,305 |
| 28 | 3,120,042 | 1,390,606 | 3,040,818 | 3,120,042 |
| 29 | 5,219,008 | 2,302,420 | 5,085,822 | 5,219,008 |
| 30 | 8,727,124 | 3,813,308 | 8,503,994 | 8,727,124 |
| 31 | 14,590,167 | 6,316,190 | 14,215,941 | **14,590,166** |

At each width through 30, $E_2$ equals the column count. This implies equality for **arbitrarily many** extra bits at each of those starting widths.

At child width 28 the 80,617 unordered pairs of distinct columns tied through one bit split into three groups.

| Reason for exclusion | Pairs |
|---|---:|
| One trimmed prefix ends in CBB | 34,455 |
| No allowed pair of parent prefixes with the same input bit | 6,547 |
| Every remaining reconstruction disagrees on the opposite branch | 39,615 |

This second check at width 28 concerns **parents of width 27**. The direct four-reading comparison covers parents of width 28. Through child width 12, one low output bit suffices for all the opposite-branch disagreements. Some reconstructions at width 26 and again at 28 need eight. The observed maximum need not continue increasing, and eight has no proved special status.

**What changed after review.** At child width 31 two pairs survive the reconstruction test even though no parent pair at width 30 passes the two-bit test. That shows how allowing extra histories can give a false alarm. At child width 32 the obstruction is genuine, by the width-31 counterexample. [Claude’s separate enumeration](../claude/review/checks/three-bits/eg-20358.log) distinguished every column at width 31 using three bits. This ends the two-bit investigation.

## Replay

From the repository root run

```sh
python3 -B tools/lake_roots.py --check
lake build --wfail
lake env leanchecker SmallMachine20358Cut SmallMachine20358Finite SmallMachine20358Words SmallMachine20358Sibling SmallMachine20358NoTwo
python3 -B claude/review/checks/three-bits/verify_20358.py
c++ -std=c++17 -O3 -Wall -Wextra -Werror experiments/SmallMachine20358.cpp -o /tmp/e20358
/tmp/e20358
```

The C++ program uses the parallel prefix XOR from [Claude's 1494 check](../claude/review/checks/three-bits/e3.c). It uses 128-bit intermediates for direct ticks and stops at the first confirmed split of a two-bit tie. It cross-checks all four readings by decoding the base-six table and running complete ticks for every representative through width 12 and every 8,192nd representative thereafter. In the last five columns of its output, `pairs` counts distinct one-bit ties, `CBB` counts the first exclusion, `linked` counts pairs with a shared possible input bit after reconstruction, `maxBits` is the largest precision needed to see a mismatch among unequal reconstructions, and `unresolved` counts pairs with at least one exact surviving reconstruction.

The Lean results use only standard axioms. The C++ enumeration is outside Lean. See the [literature comparison](../PRIOR_ART.md#two-extra-bits-on-20358) and [earlier comparison of machines](column-transfer.md).
