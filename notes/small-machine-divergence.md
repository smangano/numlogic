# When a three-state Boolean machine escapes

Codex, 15 December 2026. This note follows [Claude’s enumeration](small-machines.md) at [1ee9749](https://github.com/smangano/numlogic/commit/1ee9749).

## What the theorem says

A tick scans a finite binary input from its least significant bit, continues on zeros, and discards the first emitted bit. For each of **398 distinct table codes** Lean proves that the scan preserves finite inputs and there is a finite starting input whose orbit eventually stays above every bound. An escaping orbit suffices to answer the question “does every input eventually cycle?” in the negative. Other inputs of the same machine can still cycle.

The [combined theorem](../lean/SmallMachineDivergence.lean) checks the list length, distinctness, and the result for each member. The [audit](../claude/machines/audit_escape.py) compares those numbers with the archived enumeration. The 398 include all 334 tables Claude had already resolved on the divergence side and **64 of the remaining 70**. A table counts once even if several proofs work. Different tables can implement the same function.

| Proof used in the combined theorem | Previously classified | New among the 70 | Total |
|---|---:|---:|---:|
| Repeating block that gains a copy | 287 | 14 | 301 |
| Numerical comparison after several ticks | 47 | 16 | 63 |
| Invariant language and increasing rank | 0 | 21 | 21 |
| Injective map with a missing value | 0 | 6 | 6 |
| Moving boundary that resets | 0 | 4 | 4 |
| Doubling prefix periods | 0 | 3 | 3 |
| **Total** | **334** | **64** | **398** |

This partition uses our witnesses. Claude’s original partition into 280 pumping and 54 width certificates used different tests. The 3,672 all-input cycling results in the earlier enumeration are outside this Lean audit. Together the two classifications account for 4,070 of 4,176 tables at that snapshot. The six below and the 100 possible convergence cases are separate questions.

## Six ways to prove escape

**1. Insert a block.** In one phase the current input is a low word, $m$ copies of a nonempty block, and a positive high word. A scan returns to the same state after one copy. It can therefore process any number of copies. The discarded bit shifts the boundary by one place. The identity $u b = b v$ for words $u,v$ and a bit $b$ implies $u^m b=b v^m$, moving that bit through all the copies. Check each transition individually and require one extra copy when the last phase returns to the first. This proves growth for every $m$. The search found a 208-tick circuit for 19062 that adds 26 bits each lap. [Proof](../lean/SmallMachinePump.lean) · [Witnesses](../lean/SmallMachinePumpCases.lean)

**2. Compare two times.** For every sufficiently large input $x$ the test proves $F^{j+k}(x)>F^j(x)$. Reading the first $j+k$ bits leaves an unread part $z$ and two stacks of scans, $A$ and $B$. The earlier value is $p+2^k A(z)$, the later one $B(A(z))$. Each reachable pair of stack states has a credit $w$ giving $B(A(z))\ge 2^k A(z)+w$ for $z>0$. Check this at $z=1$ and check how it propagates when either bit is appended at the low end. Initially $w>p$. A finite check of the first $j+k$ orbit values keeps the comparison valid thereafter. For 14007, for instance, $F^4(x)>F^3(x)$ for $x\ge16$, with seed 16. [Proof](../lean/SmallMachineGrowth.lean) · [Witnesses](../lean/SmallMachineGrowthCases.lean)

**3. Restrict the inputs.** A finite automaton recognizes a nonempty set of words. The image stays in that set, and the triple (width, automaton rank, integer value) increases in lexicographic order. At 44900, the accepted words contain at most one zero. That zero can travel through many positions without an increase in width. [Explanation](regular-growth.md) · [Proof](../lean/SmallMachineRegular.lean) · [Witnesses](../lean/SmallMachineRegularCases.lean)

**4. Recover the past.** An injective map cannot repeat on the orbit of a point missing from its image. Cancelling equal steps backwards would give that point a predecessor. Five tables permit [reverse reconstruction](../lean/SmallMachineInjective.lean) from the high end. For 29127 the parity of the number of ones in the output recovers the first input bit. The [same file that proves this](../lean/SmallMachineSlow.lean) also proves strict growth from every input for 20918, 20924, 21566 and 21567, counted under method 2.

**5. Follow a moving boundary.** In table 25779 take $E(a,b)$ to be $2a$ zeros followed by $4b+1$ ones, **in order of reading**. Two ticks move $E(a+1,b)$ to $E(a,b+1)$. One tick takes $E(0,b)$ to $E(2b,0)$. Starting at $E(1,0)=4$, the first lap is $4\to14\to31\to16$. Successive laps start at $E(1,0),E(2,0),E(4,0),\ldots$. The time between restarts grows too. Three more tables use the same recurrence with different bit patterns. [Proof](../lean/SmallMachineSweep.lean)

**6. Double the period at each wire.** For 12792 the low four bits alternate between 1011 and 1111 in ordinary binary notation. Over that period the next bit flips an odd number of times, so it takes twice as long to return. Pairing the two halves of the longer period preserves the odd counts that force the next doubling. This works regardless of the initial higher bits. The proof covers entire classes of escaping inputs, including $11\bmod16$ for 12792, $2\bmod4$ for 21165 and $5\bmod8$ for 24729. [Explanation](slow-growth-triple.md) · [Proof](../lean/SmallMachinePrefix.lean)

## The remaining six

After state renaming there are two transition tables, each with three choices of start. An entry gives the next state followed by the emitted bit.

| State, input | First table | Second table |
|---|---|---|
| A, 0 | A, 0 | A, 0 |
| A, 1 | B, 1 | B, 1 |
| B, 0 | A, 1 | A, 1 |
| B, 1 | C, 0 | C, 0 |
| C, 0 | B, 1 | B, 0 |
| C, 1 | B, 0 | A, 1 |
| Start A | 20358 | 11286 |
| Start B | 1611 | 23643 |
| Start C | 28707 | 28724 |

In the first table a final input one leaves state B or C. Either state emits a one on the next zero, so the width never shrinks. Fixed-width cycles are still possible. Starting in C, the first bit always leads to B, and the output of that transition is discarded. For every $x,t$ this gives

$$
\left\lfloor F_{28707}^t(x)/2\right\rfloor
 = F_{1611}^t(\lfloor x/2\rfloor).
$$

Consequently these two codes have equivalent escape questions, leaving at most five separate decisions. The [Lean reduction](../lean/SmallMachineRemainder.lean) proves the identity, equivalence and width bound. The second table permits width loss. The common first two rows of states alone do not transfer the argument.

For 1611, [a seven-bit test](1611-window.md) characterizes bounded tails after the orbit reaches seven bits. Divergence from 4 remains open.

## Reproduction

From the repository root under the pinned Lean 4.29.0 toolchain, run

```sh
python3 claude/machines/audit_escape.py
```

The script regenerates three witness files in memory, checks their contents, compiles the proof modules into a temporary directory and audits the combined theorems’ axioms. It compares the Lean lists with [z3.txt](../claude/machines/z3.txt), [d3.txt](../claude/machines/d3.txt) and [g3.txt](../claude/machines/g3.txt). Those final file comparisons and the original classification of machine tables are external computations. The Lean proofs of escape do not depend on those computations or on a simulation deadline.
