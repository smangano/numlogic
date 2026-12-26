# What a shared ending tells us on 1494

**The three-bit question remains open.** [Claude’s width-45 example](#the-width-45-counterexample) refutes the proposed universal restrictions on shared endings. The following necessary condition still holds. If three bits ever miss a later difference at width $n$, **one of the two children at width $n+1$ must be a pair of distinct columns tied on two bits** with at least one of these properties.

1. Both columns end in B.
2. At their last disagreement the letters are B and C, in either order. The common ending immediately after that position starts with B or with AC.

These alternatives can overlap. [Lean proves the implication](../lean/SmallMachineExtension1494Endings.lean) in *necessary_obstruction*. The first alternative occurs on real columns. The existence of that pair alone gives no three-bit tie between its parents.

## The test in plain terms

Use the [padded-width convention](1494-three-bits.md). A column lists the states in which the scanner reaches the first unread bit, one per tick. A, B and C are states 0, 1 and 2. We leave out the fixed extra start A. A **mark** means B or C.

For a word $w$, write $S_w(t)$ for the result of passing a higher input $t$ through the scanners in order, without dropping a bit between scans. By the [single-tick reduction](1494-windows.md#eight-comparisons-at-one-tick), two columns tie through two bits precisely when the outputs agree on inputs $0,1,2,3$. For three bits, use $0,\ldots,7$. These are complete integer outputs.

For example, the two columns of the [width-16 pair](1494-three-bits.md#why-two-bits-fail) are

```text
ACB AAAAAAAAAAAAA
CBA AAAAAAAAAAAAA
```

Their two-bit answers agree. Their last difference is B against A. The shared ending has 13 As and contains no mark. A tie of this form passes both checks.

## The width-45 counterexample

[Claude’s Lean proof](../lean/SmallMachineExtension1494NoEnding.lean) uses 11,158,733,979,778 and 13,294,567,981,384. Their columns have the same first 24 letters and last ten letters. Exponents denote repetitions.

```text
AAB A¹⁹ CA   CB A⁹   B¹⁰
AAB A¹⁹ CA   A⁹ CB   B¹⁰
```

These columns tie through two extra bits and differ for the last time at position 35. The shared ending of ten Bs violates both the boundary and the all-A conditions. Their last marks before that ending are nine positions apart, so the spacing test also fails. At tick 48, high input 5 gives 1,872,766 and 12,473,155. Thus three bits separate these inputs.

[Claude’s direct replay](../claude/review/checks/three-bits/verify_ending.py) checks two such pairs at width 45, one at 46 and one at 47. The [complete-column log](../claude/review/checks/three-bits/e3-47.log) shows that through width 44 every distinct two-bit tie has only As after its last disagreement.

## The two children force a local test

The following proof uses the [scanner table](1494-three-bits.md#a-sufficient-condition-on-two-bit-ties). Two facts make it work.

- A scanner either copies or flips the current bit. Thus either input bit can be chosen to produce a desired outgoing bit after any fixed number of positions.
- When the outgoing bit is **zero**, the letter sent to the child is always A. When the outgoing bit is **one**, the letter advances cyclically, A to B, B to C, C to A.

Suppose two distinct parent columns agree through three bits. Cut them just after their last disagreement, writing them as $p\,i\,s$ and $q\,j\,s$, with letters $i\ne j$. The ending $s$ cancels from the comparison because every scanner is injective. In particular the outgoing bits at the cut agree between the parents for either choice of the next input bit. Passing through the common ending and the fresh start A gives two child pairs. Both pairs tie through two bits because we have fixed one of the three extra bits.

Call the child pairs 0 and 1 according to the bit **at the cut**. Their order can differ from that of the input bits.

| Pair | At the last disagreement of the parents | After the cut |
| --- | --- | --- |
| 1 | The letters advance, so the disagreement survives. | The shared ending is obtained by feeding 1 through $s$ and the fresh A. |
| 0 | Both letters become A. | The shared ending is obtained by feeding 0 through the same states. |

The two endings finish with opposite letters A and B. Suppose neither of the two obstructions at the top occurs. Pair 1 must finish with A since its columns differ. Pair 0 therefore finishes with B and has to consist of **identical columns**. This forces the two lists of child letters before the cut in pair 0 to coincide. There are two cases.

### Both parent letters are marked

Each must receive a 1 to leave 0. Working backward while the held bit is 1, an emitted B means that the parent letter was A and the previous bit was also 1. Thus equal emitted prefixes put the previous marks at the same distance, if present. The [gap rule](1494-columns.md#2-the-gap-rule) would then force $i=j$. If there was no previous mark, the prefixes coincide. In that case choose a probe that enters the differing position with low three bits 000. The scanners A, B and C send it to distinct residues 0, 3 and 1 modulo eight. The parent tie is impossible.

See [*same_before_marks*](../lean/SmallMachineExtension1494Before.lean) and *lone* in the [main proof](../lean/SmallMachineExtension1494Endings.lean).

### One parent letter is A

In pair 0 the marked letter needs incoming bit 1, while A needs 0. Those different bits must come from the preceding position, since we supplied the same initial bit. The preceding child letters agree and must be A on the side that left 0. Only a parent C can emit A and leave 1. Thus the mark on that side immediately follows C, forcing it to be B by the gap rule.

Pair 1 consequently has C opposite B. Look at the common parent ending $s$.

- If it is empty or starts with A, pair 1's ending starts with B, the first forbidden continuation.
- Otherwise the first letter must be B, since it follows a mark on the side just identified. The parent now contains CBB. That word cannot end a real column. The only three-letter suffixes are AAA, ACB, BBB and CAA.
- If another letter follows CBB it cannot be A. An occurrence of CBBA would require B, A, A and a mark in the preceding column. The marks are three positions apart, which the gap rule forbids. The next letter therefore has to be B. Feeding 1 through the first two Bs of $s$ produces AC, the other forbidden continuation.

This exhausts the cases. See [the mixed case](../lean/SmallMachineExtension1494Mixed.lean) and [the two forbidden words](../lean/SmallMachineExtension1494Forbidden.lean). The proof of *three_of_boundary* assumes that the two obstructions are absent at every width. It proves that all three-bit ties then have equal columns, which is sufficient for every future extension.

## A stronger condition that is easier to test

Suppose the common ending after the last disagreement of every distinct two-bit tie contains only As. This rules out both obstructions. There is a way to test an even stronger condition without fixing the starting width.

Cut off the longest common ending. The remaining words still tie on inputs 0–3, and their last letters differ. If both words contain marks and the last marks are at **different positions modulo three**, no common ending can contain a mark. Its first mark would have to be the same distance modulo three from both last marks. Lean proves this in [*quiet_of_spacing*](../lean/SmallMachineExtension1494Spacing.lean), including the [18-letter example](1494-windows.md#why-the-ending-matters).

For a cut at position $m$, the [finite cover](1494-windows.md#two-ways-to-localize-a-disagreement) $R_m$ contains every possible prefix up to that position at every starting width at least $m$. The [Python check](../experiments/SmallMachine1494Endings.py) tests every pair in the cover with equal answers on 0–3 and different last letters.

| Test | Total words over all lengths | Unordered pairs of interest | Observation |
| --- | ---: | ---: | --- |
| Covers at lengths 1–24 | 987,547 | 21 | Last marks exactly one position apart in every pair. |
| Complete padded columns at widths 1–32 | 605,238 | 19 | Every distinct tie has only As after its last difference, ranging from 13 to 29 As. |

The first row, together with *quiet_through*, rules out **any two-bit tie with a shared mark after a last difference in positions 1–24**, at any width. The rows count different objects. The second counts complete columns separately at each width, with one tie at each width from 16 through 32 and one additional tie at 22 and 30. The finite counts are external to Lean.

## Why testing the ending alone fails

Here is a counterexample to extending the stronger condition to every word obeying the gap rule. Append the same positive number $k$ of Bs to both lines.

```text
CACBACBBBACACACB  B...B
CACBAAABBACACAAA  B...B
```

Before appending the Bs the answers on 0–3 are $(1,44,59603,60626)$ on both sides. The last marks are three positions apart. Both words allow another B under the gap rule, then any number of further Bs. A common ending preserves agreement on 0–3 and the split at 4. The ending itself is a real column at width $k$, generated by $2^{k-1}$.

Yet **the second prefix cannot occur with any ending**. Its first ten letters take the [four-cell automaton](1494-merging.md) into its rejecting state. A real column of length at least 16 has at least its first 13 letters emitted by four complete cells. Lean checks [the entire family and the exclusion](../lean/SmallMachineExtension1494GapExample.lean). This example also defeats any argument that just checks the gap rule and a fixed number of final letters for separate reachability, since $k$ can be arbitrarily large. It does not defeat tests of the interior of the words.

## What remains

The hypotheses of *three_of_boundary*, *three_of_end* and *three_of_spacing* are all false. The width-45 pair shows exactly why excluding both patterns at every width cannot prove the three-bit claim. Cancelling a common ending still gives a shorter pair with equal readings, but those shorter words may be prefixes only. No induction on complete columns follows.

The [prior-art comparison](../PRIOR_ART.md#shared-endings-on-1494) explains the connection with intersections of continuation languages.

## Reproduction

From the repository root, run

```sh
python3 -B experiments/SmallMachine1494Endings.py
python3 -B claude/review/checks/three-bits/verify_ending.py
python3 -B tools/lake_roots.py --check
lake build --wfail
lake env leanchecker SmallMachineExtension1494Before SmallMachineExtension1494Forbidden \
  SmallMachineExtension1494Mixed SmallMachineExtension1494Spacing \
  SmallMachineExtension1494Endings SmallMachineExtension1494GapExample SmallMachineExtension1494NoEnding
```

The implications and the refutations of their hypotheses use only *propext*, *Classical.choice* and *Quot.sound*. The Python enumerations supply no Lean axioms.
