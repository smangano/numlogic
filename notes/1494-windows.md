# Where could the three-bit test fail on 1494?

**The all-width question is open.** A counterexample needs two padded inputs of the same width which agree on [all extension tests through three bits](1494-three-bits.md) and disagree later. We can now say three things about such a pair.

| Necessary condition | Evidence |
| --- | --- |
| The starting width is at least 48. | [Exhaustive computation](1494-three-bits.md#evidence-and-reproduction) through 47, independently checked in Lean through 16. |
| Some disagreement occurs at scanner position 37 or later. | Lean reduction to one prefix test, Claude’s C enumeration of 42,952,896 words. |
| The first and last disagreements span at least 11 positions, inclusive. | Lean reduction to a modular test, Python enumeration of 148,002 pairs, the gap rule and a Lean proof for the one surviving pair. |

A position here is a **tick in a list of scanner states**, counted from one. The last two conditions hold regardless of starting width. The span includes any matching letters in between. Two disagreements at positions 20 and 30 have span 11.

The [follow-up on shared endings](1494-endings.md) shows what one of the two children of a counterexample must look like. It also proves the restriction on common endings in the 18-letter example below.

## Eight comparisons at one tick

For a padded input $x<2^n$, let $w$ be the states entering the first unread bit at ticks $0,\ldots,n-1$. We omit the fixed final A. Write $S_w(t)$ for the result of sending $t$ through those scanners in order, keeping the full output of each scan. For example, $S_{CB}(t)=B(C(t))$. The [column identity](../lean/SmallMachineGrowth.lean#L68) gives

$$
F^n(x+2^nt)=S_w(t).
$$

For any two such columns $u,v$, [Lean proves](../lean/SmallMachineExtension1494Cut.lean) that the tests through $k$ extra bits are equivalent to

$$
S_u(t)=S_v(t) \qquad (0\le t<2^k).
$$

Thus at $k=3$ we can compare eight integers at tick $n$ in place of 15 integers at four times. In both formulations every scan processes the zero tail.

Why can we undo the extra ticks when a tick drops a bit? Each scanner copies or flips the current bit according to a state determined by earlier bits. It preserves the position of the first difference. Hence a stack is injective, and $j$ ticks are injective on inputs with the same $j$ low bits. The shared low bits select the same stack for the remaining high part.

Induct on $j$. At zero the claim is immediate. Suppose we already know equality at tick $n$ on every input below $2^{j-1}$. Replace a $j$-bit probe by its low $j-1$ bits. Restoring its top bit either changes nothing or flips the same output bit on both sides. The low $j$ bits therefore agree. The original test gives equality after $j$ more ticks, and injectivity within that low-bit class gives equality at tick $n$. Conversely, equal integers remain equal under further ticks.

The exact goal, formalized as *sufficient_iff_stack_eq*, is that agreement on $0,\ldots,7$ forces $S_u=S_v$ on **every** natural number for columns at the same width. Finding different lists with identical eight answers would require one further check. If they implement the same function, no extension can separate them.

## Two ways to localize a disagreement

Write the two columns as $p\,u\,s$ and $p\,v\,s$. Injectivity cancels the common ending $s$. The beginning $p$ changes the probes, so it cannot generally be cancelled.

To enumerate possible blocks of $m$ consecutive scanner positions, start with the columns of all padded $(m-1)$-bit inputs followed by A. Repeatedly pass a bit, either 0 or 1, through the $m$ positions using the [transition table](1494-three-bits.md#a-sufficient-condition-on-two-bit-ties). Retain the $m$ new states and stop when no new word appears. Call this finite set $R_m$.

[Lean proves](../lean/SmallMachineExtension1494Factors.lean) that every suffix of a real column is itself a column at the shorter width. The bit entering a suffix is whatever the skipped scanners handed it. This reduces an arbitrary block to a prefix. Once the first $m$ scanners are present, appending scanners later in the list cannot change the next update of those $m$ positions. Thus $R_m$ contains every block of length $m$ at every width. We need only containment.

### Disagreements in the first 36 positions

If the lists agree after position 36, cancel that ending. Test the first 36 scanners directly on $0,\ldots,7$. The same method works at shorter lengths. The [finite check](../experiments/SmallMachine1494Prefixes.py) groups words by their answers on $0,\ldots,3$ and compares every pair in each group on the remaining four probes.

| Length | Words in the cover | Pairs tied on 0–3 | Of those, violating C versus AC | Pairs tied on 0–7 |
| ---: | ---: | ---: | ---: | ---: |
| 18 | 26,981 | 10 | 1 | 0 |
| 24 | 339,101 | 19 | 4 | 0 |

The [Lean theorem *prefix_future*](../lean/SmallMachineExtension1494Windows.lean) takes coverage, closure and separation as explicit hypotheses. The table gives the original Python checks. [Claude’s C replay](../claude/review/checks/three-bits/README.md) reproduces the 24-letter count and finds distinct eight-reading signatures for all 42,952,896 words in the 36-letter cover. For widths below 36 we use the complete-column check. Both enumerations are outside Lean.

### Disagreements in any ten consecutive positions

Take $p$ and $s$ as long as possible, so the first and last letters of $u,v$ differ. The map $S_p$ permutes residues modulo eight. If the original eight answers agree, each residue $r$ modulo eight must therefore have a witness

$$
0\le y<256,\qquad y\equiv r\pmod 8,\qquad S_u(y)\equiv S_v(y)\pmod{256}.
$$

Indeed, take the low byte of the actual incoming value $S_p(t)$ in that residue. This is [*middle_test*](../lean/SmallMachineExtension1494Windows.lean). Allowing eight unrelated witnesses weakens the test, but the [enumeration](../experiments/SmallMachine1494Local.py) leaves only one pair among 148,002 pairs from $R_1,\ldots,R_{10}$.

```text
u = AAAAAAAACB
v = CBAAAAAAAA
```

By [the gap rule](1494-columns.md#2-the-gap-rule), a C must be two ticks modulo three after the previous non-A letter, if any. The two initial Cs here are eight positions apart. They cannot both follow the same last non-A in $p$. So $p$ contains only As.

Four of the probes form the chain $5\to3\to1\to7$ under A. A prefix of As sends them to another chain of four odd numbers. Of 128 possible starting odd bytes, 20 give agreement on the first value, eight on the first two, four on the first three and **none on all four**. Lean verifies the exclusion for every number of leading As and every common ending in *exceptional*. The gap argument uses [the existing proof of the gap rule](https://github.com/smangano/numlogic/blob/e828eb6/lean/SmallMachine1494Gap.lean#L112) separately.

## Why the ending matters

The proposed C versus AC condition fails even on [complete columns at width 36](1494-three-bits.md#a-sufficient-condition-on-two-bit-ties). The two earlier examples below show how the different reachability checks work.

1. **The gap rule alone is insufficient.** ACBACACBBBBBAA and ACBACBBACACBAC both obey it. They give $(1,2,29863,44)$ on $0,\ldots,3$ and first differ as A versus B. Neither can occur. Each contains $CB^rA$ for $r=5$ or $2$. The preceding column would need B, then $r$ As, then a non-A. The two marks would be $r+1$ ticks apart, forbidden by the gap rule. The transition table forces this because C can only come from B on 0, leaving 1, and B can only come from A on 1, leaving 1 again.
2. **Individual reachability is insufficient.** The following prefixes do occur, at width 24. The space separates the first 18 letters from their actual endings.

```text
15,071,647    BBBAAAACACAAABACAC ACACAA
15,004,626    BBBAAAACACAAAAAABA AABACB
```

In isolation the first 18 letters give $(2488,8105,2,119675)$ on the first four probes, then 1,788,028 versus 1,933,044 on input 4. They first differ as B versus A. Lean checks the two prefixes, the tie, the shape violation and the split in *prefix_obstruction*.

Could they occur with a common ending? Their last non-A letters are at positions 18 and 17. The first non-A of a common ending would need the same gap modulo three from both positions. This is impossible, so the ending would have to be all As. At widths 18–23 the second prefix is absent. From width 24 onward that prefix would have to continue with at least six As, and the resulting word is absent from $R_{24}$. The [prefix check](../experiments/SmallMachine1494Prefixes.py) verifies both absences. The width-36 example has a different common beginning, which allows both columns to end in the same string of As.

## An infinite family that probe 5 separates

The width-16 pair 19450 and 56826 starts with CBA and ACB respectively, followed by 13 As. [Lean proves](../lean/SmallMachineExtension1494Powers.lean) that $(CBA)^m$ and $(ACB)^m$, followed by any common ending, tie on $0,\ldots,3$ and split on 5 for every $m\ge1$. These are identities about scanners. Reachability for every $m$ is not assumed.

On even inputs $2x$ both triples give $2A^3(x)$, and both fix 1 and 3. On $5+8x$ the first gives $5+8B^3(x)$ and the second gives $5+8S_{ACB}(x)$. The second fixes 5. If the first returned to 5, then $B^{3m}(0)=0$. Since $A(1+2x)=1+2B(x)$, the scan A without dropping a bit would return 1 to itself, contradicting [*no_repeat*](../lean/SmallMachineCopyRaw.lean#L185).

With an arbitrary common beginning as well, [*shifted_powers_separate*](../lean/SmallMachineExtension1494Windows.lean) excludes every $m$ not divisible by eight. One transformed probe is $5+8x$. On its upper part, $B^3$ and $S_{ACB}$ both return every residue modulo eight after eight applications, and their results differ for every residue after one through seven applications. This argument leaves multiples of eight with a common beginning untreated.

## Reproduction

From the repository root, run

```sh
python3 -B experiments/SmallMachine1494Prefixes.py
python3 -B experiments/SmallMachine1494Local.py
python3 -B experiments/SmallMachine1494Extensions.py
lake build --wfail
lake env leanchecker SmallMachineExtension1494Cut SmallMachineExtension1494Factors \
  SmallMachineExtension1494Powers SmallMachineExtension1494Windows
```

The new modules use only the standard axioms. The 24-letter enumeration and the list of candidate pairs through span ten are Python checks. For the additional 36-letter computation run [Claude’s program](../claude/review/checks/three-bits/wties.c) with arguments `36 27`. None of these enumerations is part of the kernel replay. The [prior-art comparison](../PRIOR_ART.md) distinguishes this problem from testing unrestricted products on finite words.
