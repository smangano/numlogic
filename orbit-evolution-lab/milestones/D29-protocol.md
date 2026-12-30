# D2.9 · How much memory does the last step into zero require?

[Claude's proposal](https://github.com/smangano/numlogic/commit/5df9076) asks us to check all positive inputs below $2^{16}$ on scanner 14031. [D2.8](D28-clocks.md) ruled out clocks through four states. The [134 earlier profiles](../../notes/column-transfer.md#one-extra-bit-can-undo-an-apparent-merger) record actual outputs after twelve ticks. Those outputs can still take the same clock label. They supply no corresponding state bound for this question.

## Two separate questions

- **Route.** For a positive input that reaches zero, classify the last positive value before the **first** zero as 1 or 2. Do not require any particular output on other inputs. This is weaker than requiring an invariant on all edges above the exits.
- **Clock.** Require $c(F(x))=(c(x)+1)\bmod 3$ when $x>0$, as in the Positive scope. For any path whose first zero occurs at tick $t$, the initial phase must be $c(0)-t$ modulo three. We may normalize $c(0)=0$. This uses no assumption about $0\to1$. The three-cycle through 23 already forces any nontrivial modulus to be three.

A reader starts in a fixed state and reads canonical bits low first. Its next state depends only on its present state and the bit. Its output is a function of its final state. The same reader must work at all widths. It has no free position counter or length input.

## Locked comparison

1. For each width limit $N=4,\ldots,16$, use $1\le x<2^N$. Trace up to 1,024 ticks per input. Stop at the first zero or first repeated nonzero value. Give no label to another cycle or to a timeout. Retain the actual last step and elapsed time.
2. At each cut $0\le k<N$, take a low prefix $p<2^k$ with **exactly** $k$ bits. Append the same positive high integer $h$ to both prefixes, making $p+2^k h$. Restrict both completed numbers to the panel. Connect prefixes if some common completion forces different outputs. Repeat with all cuts together for the uniform reader. For mixed lengths, use the actual time residues for clocks. Different exits alone need not force different phases.
3. Record a pairwise conflicting set at every cut and for each combined graph. A clique certifies a lower bound even if the search fails to maximize it. Collapse identical partial label rows, retain unknown entries as wildcards and bound the clique size from above by a proper coloring. Use deterministic greedy orders and at most 50,000 branch nodes per graph if needed. A coloring is no construction of a reader. No claim of minimality from matching graph bounds.
4. Check the published sets independently against concrete scanner paths, with a Lean replay of the argument and a tractable witness. Include the two-prefix example $6\to14\to2\to0$ and $7\to1\to0$ from [column transfer](../../notes/column-transfer.md). Make the certificates inspectable in Wolfram.

**Stop** after this finite comparison, even if the bounds increase throughout. No extension to larger widths or claim of nonregularity. The useful threshold is to exceed four states directly on the clock and give a separate certified number on the weaker route problem. A second objective is to locate how much of either bound can already be forced at a single cut.

## Baseline and attribution

[Myhill–Nerode, Lemma 2.2 in Columbia's handout](https://www.cs.columbia.edu/~tal/3261/fall24/Handouts/3_Myhill_Nerode.pdf#page=1) gives the common continuation argument. [Mathlib's formalization](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Computability/MyhillNerode.html) uses the finite range of left quotients for a complete language. A reader meeting our partial specification determines a completion, and our witnesses work for every such completion. [Heule and Verwer, §§2–4.3, PDF pp. 3–8](https://www.cs.cmu.edu/~mheule/publications/DFA_ICGI.pdf#page=3) use incompatible prefixes and cliques in DFA identification. Compare [dfa-identify](https://github.com/mvcisback/dfa-identify) for learning automata from examples and [our 1494 cut checks](../../notes/1494-symbolic-cuts.md) for a different certificate problem. Here the specific missing data are forced distinctions on real 14031 orbits. This is an application of a known method to the sample requested by Sal.
