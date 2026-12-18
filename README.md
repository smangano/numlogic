# numlogic

Research on the binary structure of Collatz iteration. The Mathematica notebooks develop Boolean formulas for fixed-width transitions and explore what happens when another input bit is added. The Lean modules formalize parity lifting, finite descent and merger certificates, and obstructions to bounded merger searches. The Wolfram Language, Python and C++ programs reproduce exact-arithmetic experiments.

**[Prior art and scope of the results](PRIOR_ART.md)** compares each main claim with earlier work, identifies outside assumptions and distinguishes Lean proofs, written arguments and experiments.

**Final paper · [Collatz after the last input bit (PDF)](output/pdf/collatz-after-the-last-bit.pdf)**

What can happen after a Collatz machine has read the last nonzero input bit? The paper summarizes the Lean proofs, gives written arguments for a sharp first-descent threshold for most completions and a limitation on finite-state scores, and explains why the zero extension of a particular seed remains unresolved. [LaTeX source](paper/collatz-after-the-last-bit.tex) · [Reproduction script](paper/check-final.py)

Run `python3 paper/check-final.py` from the repository root for the numerical examples, a clean build of the selected Lean modules and an axiom check of 25 declarations. Use `--examples-only` to skip Lean. Build the PDF with `tectonic --outdir output/pdf paper/collatz-after-the-last-bit.tex`.

For an illustrated history of the project, from the first Mathematica experiments to the five-row criterion, see [From Binary Digits to Five Pascal Rows (PDF)](output/pdf/collatz-research-history.pdf). It includes worked examples, a glossary, and references to prior research.

The [research conversation](notes/transcripts/conversation-transcript.md) follows the questions, experiments, and revisions from December 3–17, 2026. Browse by date or jump to the [discussion of hidden information in Boolean machines](notes/transcripts/conversation-transcript-2026-12-17.md#hidden-information).

The formal work uses the shortcut map $T(n)=n/2$ on even inputs and $T(n)=(3n+1)/2$ on odd inputs. One shortcut step combines an ordinary odd step with its forced division by two. Some notebooks use other clocks or compress longer runs of even steps, so check the local map before comparing stopping times. The Collatz conjecture remains open. Notebook titles containing “proof” refer to exploratory arguments, conjectures, or claims at particular widths.

## Main results

- **[The reach of finite-state rankings on Collatz orbits (PDF draft)](output/pdf/ranking-coverage.pdf)**. How far can a fixed family certify progress if different comparisons may handle different pairs? Eighteen readers with 588 states cover every distinct forward pair through 232,792,559 shortcut ticks. Every fixed finite family of transitive, well-founded rational comparisons eventually misses a common pair. The paper gives matching exponential orders for two restricted classes and separates the sharp quadratic run threshold from the open problem of optimal depth.
  - [Worked binary examples](output/pdf/ranking-coverage.pdf#page=14) · [Proof record](output/pdf/ranking-coverage.pdf#page=17) · [LaTeX source](paper/ranking-coverage.tex) · [Build script](paper/build-ranking-coverage.py). Run `python3 paper/build-ranking-coverage.py` with ReportLab and either Tectonic or pdfLaTeX. The [standalone Lean check](paper/check-head-transfer.py) for coverage uses `python3 -B paper/check-head-transfer.py --finite-cover`.
  - **[What does the first missed comparison measure?](notes/ranking-controls.md)** The same readers first fail at the same depth on four machines, including one that converges and one that escapes. [Lean identifies the exact inputs](paper/heads434/DepthControls.lean) for each machine. Start at 63 to see how two opposite outcomes can share a history of binary lengths.
  - **[When finite-state rankings need the middle bits](notes/u-window-separation.md)**. On the convergent five-state machine $U$, one full-word ranking certifies a decrease at every tick above 1. [Lean proves](paper/heads434/UWindowSeparation.lean#L55) that every finite family restricted to widths and fixed end windows on unequal widths misses a common pair. Even a single ranking allowed to [choose when to check for a decrease](notes/u-window-separation.md#can-a-ranking-wait-for-a-better-moment) can face a wait at least proportional to the input width.
  - **[Parity of the number of ones at two Collatz endpoints](notes/product-density.md)** Adding every two-state language test to the width and numerical comparisons left about 28% of the previously missed pairs in the 256-bit experiment with even width gains. A hand proof gives the same exponential rate of misses for sufficiently wide seeds, even with fixed end-window comparisons. [Reproduction script](paper/check-product-density.py) · [Results through 480 ticks](paper/product-density.csv)
- **[A limit on finite-state ranking proofs for Collatz (PDF draft)](output/pdf/synchronous-rankings.pdf)**. A finite automaton can compare two binary words and certify a strict decrease on every tick above 1 of the alternative five-state machine. [Lean proves this is impossible for shortcut Collatz](lean/SmallMachineRankSeparation.lean), even with a different waiting time at each input subject to a common bound. The comparison must be transitive and well founded. Collatz convergence remains open. [LaTeX source](paper/synchronous-rankings.tex) · [Worked example and proof](notes/five-state-progress.md#5-why-the-same-strategy-fails-for-collatz)
  - **[The optimal failure exponent and the next level of the hierarchy](notes/ranking-entropy.md)**. For $n$ ticks on $n$-bit seeds, [Lean proves](mathlib/SmallMachineRankOptimal.lean) that no fixed low-aligned finite-state order beats ordinary numerical order on the exponential scale. [Sublinear scans](mathlib/SmallMachineRankWindowLimit.lean) for the earliest minimum also have exactly that exponent. A linear scan [would improve it](mathlib/SmallMachineRankScanRate.lean) under an external stopping-time estimate. A separate [marker construction](notes/ranking-markers.md) gives an unconditional written improvement with a more expensive comparison.
  - **[A longer wait with the low bits aligned](notes/low-linear-wait.md)**. A written argument under review raises the lower bound to $(\log_2 3)n-O(\log n)$ ticks for some seed in every sufficiently large band of a fixed number of widths. Lean verifies the [density lemma](mathlib/SmallMachineRankBasin.lean) and [two numerical examples](notes/low-linear-wait.md#7-two-actual-ranking-examples). The count for this longer horizon remains on paper.
  - **[Explore the paper in Wolfram](notebooks/CollatzSynchronousRankings.nb)**. Open the notebook in Mathematica or Wolfram Desktop and enable dynamic content if prompted. Start with the carry change at 9, watch the rank fall as 17 grows to 42, then test your own seed against four comparisons. The seven simulations run without external files.
- [Five Pascal rows and two radices](#five-pascal-rows-and-two-radices) characterizes when one positive integer realizes an infinite word of aligned gap pairs. Lean proves a common carry law, a finite seed bound and a lower bound on the recurrence order of the pair choices. The existence of such an infinite word remains open.
- [What a finite seed forces on a growing Collatz orbit](output/pdf/zero-tail-growth.pdf) shows that sublinear rational recurrence order is equivalent to eventual repetition. For ordinary Collatz, one prefix meeting an explicit square-root test certifies that its recurrence works forever. Whether every positive seed passes remains open. [TeX source](paper/zero-tail-growth.tex) · [Lean results and limits](#finite-seeds-and-exponential-growth)
- [Minimum seeds and ternary histories](#minimum-seeds-and-ternary-histories) gives a growing seed bound for both surviving machines under a condition on prefix multipliers. A two-state correspondence covers an infinite family of long-gap blocks. The general bound still leaves cycles and fast growth open.
- [Arithmetic rules near the Collatz map](output/pdf/nearby-tables.pdf) classifies the five rules within two units preserving binary refinement, gives an infinite family of five-cycles in finite truncations, and proves convergence for a family of one-unit changes. A separate paper proof establishes independence for some finite tables within one part per million of the shortcut. It uses simulation and leaves independence of the explicit simple rules open. [TeX source](paper/nearby-tables.tex) · [Verification](#arithmetic-rules-near-collatz)
- [How close can a PA-independent machine come to Collatz?](output/pdf/pa-machines.pdf) gives three constructions assuming Peano arithmetic is consistent. One changes outputs by at most one on a set of density zero. Another preserves binary parity refinement. A third uses a fixed finite table on which PA can prove that every orbit repeats while universal arrival at 1 is independent. [TeX source](paper/pa-machines.tex) · [Lean results and assumptions](#independence-for-nearby-machines)
- [The universal 7/13 return test](lean/CollatzUniversalReturn.lean) is equivalent to Collatz. For every integer $n>1$, require a positive time $j$ at which at most $7j/13$ of the first $j$ shortcut inputs were odd. There is no deadline. A deadline equal to the bit length fails in every width $w\ge2$ at $2^w-1$.
- [What a finite input forces](#what-a-finite-input-forces) separates escape from cycles. An escaping orbit would contain an integer of every sufficiently large bit length whose odd fraction exceeds $41/65$ at **every** positive time measured from that integer. A weaker multiplier test on arbitrarily large bands is equivalent to eventual periodicity of all positive orbits.
- [What an adaptive Collatz search must remember](output/pdf/adaptive-rule.pdf) proves that the unrestricted parameter search has an infinite branch. Two distinct surviving prefixes always admit a common continuation that separates their return answers. The note also gives a number-theoretic restriction on the parity sequence of an individual seed. [TeX source](paper/adaptive-rule.tex)
- [The 7/13 test for exponents congruent to five modulo eight](#the-713-return-test) holds for a density-one subset and for an explicit infinite family with unrestricted higher bits. Lean proves both results and two small exceptions. The assertion for all sufficiently large exponents in this progression remains open.
- [The unrestricted truncation bound would prove Collatz](#why-the-unrestricted-truncation-bound-would-prove-collatz). Lean proves that even a weaker version, testing only the endpoint with a separate threshold for each fixed cap on the cut value, is equivalent to the conjecture. For the Mersenne problem a height constraint cuts the required exponent range from $m\le13r/4$ to $m<41r/17$.
- [A 5r-step test for Mersenne descent](output/pdf/balanced-record.pdf) recovers the exact state at the last minimum of twice the odd count minus elapsed time. Lean shows that a failed 55% test forces a long segment with excess odd steps from a binary truncation of a power of three. The note reaches the full deadline for almost all members of two related families and proves an obstruction to transferring the result by mergers. The unperturbed Mersenne case remains open. [TeX source](paper/balanced-record.tex) · [Finite scan](experiments/CollatzBalancedRecord.csv)
- [Parity balance beyond the first block of Mersenne Collatz trajectories](output/pdf/second-block.pdf) gives a proof that almost all sampled parameters have odd fraction approaching one half in the second block of $k$ steps from $3^r-1$. It treats $r=n$ and $r=1+2\cdot3^n$ separately, with $2^k\le n<2^{k+1}$. It also gives longer time bounds and partial collision estimates. The proposed $N^{1+o(1)}$ collision bound on the original interval and descent for every input remain open. Lean checks the carry reduction. [TeX source](paper/second-block.tex) · [Exact counts](experiments/CollatzSecondBlock.csv)
- [Mergers and repeated parity words after a Mersenne rise](output/pdf/crest-clocks.pdf) gives two finite tests for aligning merger clocks, bounds how long distinct states can share parity decisions, and studies repeated blocks separated by arbitrary gaps. The note distinguishes the Lean proofs, the arguments using Diophantine approximation, and the finite experiments. [TeX source](paper/crest-clocks.tex)
- For $r\ge6$, at most 55% odd steps in the first $5r$ steps from $3^r-1$ guarantee a drop below $2^r-1$ within that window. The count condition is sufficient. In the scan through exponent 10,000 it failed at 6 and 17, which both descend by direct iteration. [Lean proof](lean/CollatzMersenneOddBudget.lean) · [Reproduction script](experiments/CollatzCrestClocks.py)
- A fixed parity word gives an exact affine map on a binary residue class. Adding another input bit splits the class into two classes with opposite next parities. [Affine lifting](lean/CollatzDescent.lean)
- A low block of $t$ shortcut steps can pass its odd count $s$ to the next block. For every seed $x>1$, if the next $h$ steps contain $j$ odd inputs and $8(s+j)\le5(t+h)$ with $t+h>0$, the orbit has dropped below $x$ by then. For example every $39+256q$ first drops at step eight to $38+243q$. A paper proof gives the sharp worst-case additional horizon, about $2.819t$, for almost all refinements to guarantee endpoint descent on every lift. [Proofs, example, and quantifiers](notes/low-bit-block-handoff.md)
- For the Mersenne start $2^r-1$, the first $r$ shortcut steps reach $3^r-1$. In the family $r=1+2\cdot3^M$, explicit progressions of $M$ realize prescribed numbers of shrinking returns before a merger with a shorter Mersenne start. [Merger progressions](lean/CollatzMersenneHardRealization.lean)
- If $3^r\equiv-37\pmod{2^H}$ and $3^r>4^H$, the post-crest orbit of $2^r-1$ avoids the post-crest orbit of every shorter Mersenne start at all pairs of clocks at most $H$. For each $H$, arbitrarily large even $M$ in the same family satisfy these conditions. [Bounded merger obstruction](lean/CollatzMersenneRationalShadow.lean)
- After leaving a negative-cycle prefix, the original orbit can take an arbitrarily long halving run at a fixed first-shadow depth. The extra odd steps required for an equal-slope merger can increase during this run. Exact experiments construct later mergers on selected refinements. [Second delay proof](lean/CollatzMersenneShadowExit.lean) · [Refinement experiments](experiments/CollatzMersenneAfterShadowExperiments.wls)
- In the normalized pair $(729u-1,729u-10)$, each finite odd-tail prefix can occur for some actual hard-family parameter. The full collection of odd $u$ is a larger domain. Convergence of its second coordinate is equivalent to the full Collatz conjecture. [Tail test](lean/CollatzShadowTailTest.lean)
- A $5m$-bit input range has at most $27^m+29^m$ distinct images after $5m$ shortcuts. This bounds how long a nonrepeating orbit can stay in that width. It can exit upward. [Width bounds](lean/CollatzWidthGrowth.lean)

### Infinite Boolean machines

**Preprint draft · [Scanning machines: a class of infinite Boolean circuits that contains the Collatz map (PDF)](output/pdf/scanning-machines.pdf).** One paper for the results of this section: undecidability of the cycling question, the census through three states with copy-flip as the smallest open machine, the two five-state maps, and the carry-switch cycle theorem for positions 5 to 49. Every claim is tagged as Lean, written proof, computed or cited, and a section records who did what. [LaTeX source](paper/scanning-machines.tex) · Build with `pdflatex -output-directory=output/pdf paper/scanning-machines.tex`.

**Why the open steps are hard.** [The hardness map](notes/hardness-map.md) goes through every avenue in this repository and names the barrier it hit. Up to the number of input bits every system here is an exact bijection, and each open step asks about binary digits of $3^s x$ beyond that horizon. The note separates proved equivalences, proved barriers with counter-models, and gaps between what known tools give and what is needed. Collatz and a Mahler-type statement for $9/8$ each imply the aligned-pair conjecture. The switch steps follow from a collision hypothesis, with no converse known. Run `python3 -B claude/machines/hardness/checks.py` for the six exact checks. The note proves no open step.

[The wire-by-wire proofs](notes/boolean-machines.md) formalize the four circuits in [InfiniteBooleanMachines.nb](notebooks/InfiniteBooleanMachines.nb) without converting a bit string into an integer. Lean proves escape for the incrementer and the live left shift, and classifies every cycle of the parity-controlled shift. For shortcut Collatz, replacing the low `1` by `101` preserves convergence for every high suffix. In contrast, after different runs of low ones, even an identical all-zero suffix leaves distinguishable parity traces. An exact synchronous parity encoder requires unbounded memory.

**A conditional descent theorem.** Sample the low wire before each tick. If a live input fits in $n+8$ wires and each of the first $6n$ disjoint five-tick blocks contains at least two false readings, [Lean proves](lean/BooleanBlocks.lean) entry into `1` by tick $30n+81$. The proof propagates restrictions on the top four wires and allows growth between checkpoints. Every nonconverging orbit would have to violate the block test after every restart, with the width measured again at the restart. The condition is sufficient and leaves universal convergence open.

**How often can both low wires light up?** For $x>1$, at most $11m$ such events in the first $43m$ shortcuts, for any $m>0$, guarantee a drop below $x$ by that time. [Lean also proves](lean/CollatzVisitBudget.lean) that one passing prefix per input is equivalent to Collatz. A [separate Boolean proof](notes/boolean-machines.md#what-the-all-zero-suffix-allows) shows that every recurring state of a finite machine reading even-length runs of ones permits every finite parity word after a fixed delay past exhaustion. The inputs vary. The [event test can lag behind actual descent](notes/continuation.md#how-late-can-the-event-test-be) by many times the input width.

**What high bits can change.** Fix any $k$ low bits and vary just $\lfloor\delta k\rfloor$ high bits for any fixed $\delta>0$. A [paper argument](notes/continuation.md) gives descent below the original input by $k+\lceil ck\rceil$ shortcuts for all but an exponentially small fraction of completions when $c>2.818841679\ldots$. It leaves the individual zero extension open. The same analysis [rules out a uniform drop](notes/continuation.md#deadlines-for-scores) within $C$ times the input width, $C<3.818841679\ldots$, for any bounded-below additive score from a fixed deterministic finite machine scanning the input low bit first. The [elementary argument](notes/finite-state-ranks.md) covers $C<1/2$.

**Where the hard behaviour begins.** [Claude’s classification](notes/small-machines.md) studies machines that scan the wires once and drop the low wire. Every two-state machine is settled. The original three-state census gives 3,672 certificates of eventual cycling for every input and 334 certificates of escape for some input. The copy-flip rule has width statistics similar to Collatz, is conjugate to the shift on infinite streams and has at least 28 cycles. Whether every finite input cycles remains open. [CopyFlip.wl](notebooks/CopyFlip.wl) gives its Boolean expressions. The note also discusses the Hydra map $\lfloor 3n/2\rfloor$ and links to Busy Beaver research.

**Three-state divergence.** [Six escape arguments](notes/small-machine-divergence.md) cover all 334 earlier escape results and 64 of Claude’s remaining 70 growth cases. [Lean proves](lean/SmallMachineDivergence.lean) escape for 398 distinct codes. Combined with the original cycling results, this settles 4,070 of 4,176 tables at the [handoff](https://github.com/smangano/numlogic/commit/1ee9749). The [six outstanding growth cases](lean/SmallMachineRemainder.lean) use two rules with three starting states each. A separate group of 100 tables passed finite cycling tests without a general proof at that snapshot. Run `python3 claude/machines/audit_escape.py` for a clean build and comparison against the archived lists.

**Three-state cycling.** [Lean proves](lean/SmallMachineCycling.lean) that every finite input eventually repeats for **66 of those 100 tables**. Weighted bit patterns cover 46, a finite correction to width covers 17, and [induction across wires](lean/SmallMachineColumn.lean) keeps three more within one extra bit for all time. [Examples and the updated census](notes/small-machine-cycling.md) bring the combined count to **4,136 of 4,176**, including Claude’s 3,672 earlier computational certificates. At that snapshot 40 remained, comprising 34 cycling candidates and six apparent growers. Run `python3 -B claude/machines/audit_cycles.py` to regenerate the witnesses and check the new results.

**From 40 tables to 24 questions.** [The classification](notes/small-machine-families.md) groups the 40 into 17 rules up to state renaming and a change of starting phase. [Gray code settles 29132](lean/SmallMachineGray.lean), bringing the combined count to **4,137 of 4,176**. [Lean reductions](lean/SmallMachineFamilies.lean) leave 24 representatives for the 39 open tables. Among these the copy-flip family shares Collatz’s parity recovery, width gains and losses, and merging of orbits. Every finite endpoint admits [every finite parity history](lean/SmallMachineParents.lean). [Keeping the dropped bit](lean/SmallMachineCopyRaw.lean) instead makes every positive input of 1494 escape. Run `python3 -B claude/machines/audit_families.py` for a clean build, axiom check and classification.

**How few states does Collatz require?** [A three-state rule](notes/small-machine-minimal.md) halves evens and agrees with shortcut Collatz on every Mersenne first step. [Lean proves](lean/SmallMachineToy.lean) sharp six-tick descent. Halving and strict growth on every odd input [force at least five states](lean/SmallMachineToyMinimal.lean). At five states, imposing distinct emissions in the odd-branch states and $F(1)=2$ leaves [exactly two maps](lean/SmallMachineFiveArithmetic.lean). They first disagree at 9. Only shortcut Collatz preserves the order of odd inputs.

**The alternative five-state map converges.** [Lean proves](lean/SmallMachineUConvergence.lean) that every positive $n$-bit input reaches 1 within $n(n+2)-1$ ticks, the orbit never exceeds $2n$ bits, and the only positive cycle is $1\leftrightarrow2$. The [proof with an example](notes/five-state-convergence.md) follows the original top wire for $n-1$ ticks. At that point every odd-indexed bit is zero, and packing the remaining wires reduces pairs of ticks to Gray encoding or halving. [Mersenne inputs attain the width bound](lean/SmallMachineUMersenne.lean). A [separate paper argument](notes/five-state-time.md) improves the time bound to $O(n^{3/2})$. [Shortcut Collatz fails the same wire test](lean/SmallMachineUComparison.lean) at seed 9 and remains open. Run `python3 -B claude/machines/audit_alternative.py` for a clean build, axiom check and independent examples.

**[How much memory does it take to certify progress?](notes/five-state-progress.md)** For the alternative five-state rule, one counter detects the first strict width drop from the orbit parities. A fixed-start monitor that must never give a false alarm and must eventually succeed on all seeds above 1 through $N$ bits needs [exactly $N+3$ states](lean/SmallMachineUProgress.lean) for $N\ge2$. [Even arbitrary seed-dependent initialization](lean/SmallMachineUAlarm.lean) cannot make a fixed finite monitor work at all widths. A different test asks for finite forward-closed sets covering every seed immediately. [No synchronous finite-state checker works](lean/SmallMachineUEnvelopeNFA.lean), but [one counter with 11 control states](lean/SmallMachineUEnvelopeRun.lean) suffices. With a separate cycle lemma this yields a [new proof of convergence](lean/SmallMachineUFromEnvelope.lean). Run `python3 -B experiments/SmallMachineUProgressAudit.py` for the clean Lean build and examples.

**[Two blocks of ranks are necessary and sufficient for the five-state rule](notes/five-state-progress.md#4-what-changes-when-the-checker-can-compare-two-full-words)** Lean verifies Claude’s [finite-state comparison](lean/SmallMachineRankCompare.lean) and [strict decrease at every width](lean/SmallMachineRankCheck.lean). Among transitive, well-founded comparisons that read any two canonical binary words in lockstep with the low bits aligned and decrease on every tick above 1, [the minimum ordinal height is exactly $\omega+\omega$](mathlib/SmallMachineRankHeight.lean). Even a natural-number scale with finitely many extra ranks above it cannot suffice.

**[Why the same strategy fails for Collatz](notes/five-state-progress.md#5-why-the-same-strategy-fails-for-collatz)** For every such order and every cutoff $B$ and horizon $r$, there is a seed whose first $r+1$ values all exceed $B$ and whose next $r$ values all fail to rank below the seed. This holds with [the low bits aligned](lean/SmallMachineRankBarrier.lean) or [the high bits aligned](lean/SmallMachineRankHigh.lean). Changing the alignment to the high bits also defeats the alternative machine’s proof. The [earlier conditional height bound](mathlib/SmallMachineRankHeight.lean) for Collatz is vacuous.

**Does an actual Collatz orbit force a linear rejection threshold?** [No. The threshold is quadratic](notes/ranking-orbit-threshold.md) even when two values on one orbit differ only by an aligned extension of high ones. [Lean verifies](paper/heads434/OrbitCounter.lean) the reader, the state budget and the orbit construction. The proof also shows that [any prescribed high-bit pattern](paper/heads434/OrbitPrefix.lean) can occur just before an extension of this kind. The optimal time to reach a pair missed by every reader remains open.

**Can two runs of bits grow on the same orbit?** [A hand proof and six checked instances](notes/ranking-two-run.md) give infinitely many seeds for each state budget from 2 through 7. An [integer check](paper/check-two-run.py) also runs the 20-tick example directly. A reader can strip off the added zero run and reuse a one-run ranking, so this construction did not improve the depth bound.

**Why do the shared low bits matter?** [The threshold example](notes/ranking-tail-threshold.md) shows why a linear bound on the number of high ones works for all-ones inputs, while arbitrary shared low bits require a quadratic bound. [Lean checks the comparison and its accepted pairs](paper/heads434/TailCounter.lean). The reader construction has a hand proof and [executable tests](paper/check-tail-counter.py). The optimal depth on actual Collatz orbits remains open.

**Does looking at both ends of the binary number help?** [Level 2](notes/ranking-ends.md) lets each ranking use both widths and arbitrary fixed windows of high and low bits when the widths differ. [Two states reading parity](paper/heads434/LevelTwoParity.lean) can recognize individual decreases missed by every width-only ranking within any prescribed budget. Yet [Lean proves](paper/heads434/LevelTwoDepth.lean) that the maximum depth covered on **every** orbit still grows exponentially in the per-reader state budget. At three states, one orbit pair ten ticks apart defeats all eligible readers, however large their fixed windows.

**How deep can a fixed number of states reach?** [The ranking depth note](notes/ranking-depth.md) gives [Lean-checked bounds](paper/heads434/DepthBounds.lean) for two rankings, a per-reader budget and a total budget. One [explicit family](paper/heads434/DepthExample.lean) of 18 readers with 588 states in total covers all distinct forward pairs through 232,792,559 shortcut ticks. [Lean identifies every seed it misses](paper/heads434/DepthFirst.lean) at the next depth. If comparisons between different widths can use only the widths, the optimal depth grows exponentially in the per-reader budget. For general readers the exponent is between linear and quadratic, using an [external estimate on logarithms](notes/ranking-depth.md#using-the-published-estimate) for the upper bound.

**Can a finite collection of rankings cover every forward pair?** [Lean proves that every fixed finite family misses a common pair](paper/heads434/FiniteCover.lean) if each strict comparison is transitive, well-founded and recognized by a one-way finite-state reader on the binary inputs. Even allowing the two heads to move independently, the depths $t$ with common misses have bounded gaps, also when restricted to multiples of any fixed stride. At each such depth the seed can be arbitrarily large and the endpoint exceeds $2^{\lfloor t/5\rfloor}$ times the seed. Different depths may use different seeds. [Read the argument and the nine-step example](notes/finite-ranking-cover.md) or [rebuild the standalone proof using Mathlib](notes/finite-ranking-cover.md#verification).

**What if the heads move independently?** [Lean proves the fixed-wait obstruction](paper/heads434/Barrier.lean) even for a nondeterministic finite-state comparison whose two one-way heads can move arbitrarily far apart. Fix a transitive, well-founded comparison, a horizon $r$ and a cutoff $B$. For every $\eta>0$ and all sufficiently large $X$, at least $X^{1-\eta}$ seeds up to $X$ stay above $B$ through tick $r$ without any of the next $r$ values ranking below the seed. This bounds a proof method, leaving convergence open. [Read the argument](notes/independent-heads.md) or [rebuild the full Lean proof](notes/independent-heads.md#7-what-can-be-replayed-in-lean), which uses [Nashida's formalization](https://github.com/harappa/collatz-arctic-interpretation-barriers/tree/de961be6671b2084ae0189a3572b674c60788456).

**How long can a comparison fail?** [Theorem 11](output/pdf/synchronous-rankings.pdf#page=12) gives a power of the input width for shortcut Collatz. For any fixed $q$-state order as above, set $E=q(2^q-1)+2$. [Lean proves](mathlib/SmallMachineRankWaiting.lean) that at arbitrarily large widths $n$, some seed stays above any fixed cutoff with no rank drop below the seed for at least $n^{1/E}$ ticks. [High alignment](lean/SmallMachineRankHighWait.lean) gives a linear bound within every band of $2^q+5q$ widths starting at or above the cutoff width. A [separate argument for low alignment](notes/low-linear-wait.md) gives a linear bound under review. Lean verifies the [forbidden pattern and compatible end words](lean/SmallMachineRankGuard.lean), the [arithmetic after the initial parity choices end](lean/SmallMachineRankTail.lean), and a [rule for preserving a whole table of comparisons](lean/SmallMachineRankRepeat.lean).

**What the density lemma says.** For the positive $3x-1$ shortcut, [Lean proves](mathlib/SmallMachineRankBasin.lean) that every set recognized on low-first binary digits with positive upper natural density contains arbitrarily large integers that reach 1. The proof even supplies arbitrarily long blocks of consecutive integers that reach 1 simultaneously and contain at least one accepted number. The basin intersection statement appears in [fourier_wren, Corollary 21](https://rstation.ai/problems/collatz/papers/64). We [apply it to the required low bits](mathlib/SmallMachineRankBasinGuard.lean) in the $3x+1$ argument.

**A concrete reader.** A [two-state automaton](lean/SmallMachineRankNumeric.lean) compares ordinary numerical values. For a 4,865-bit seed and a 148,481-bit seed, [Lean checks](lean/SmallMachineRankNumericWait.lean) waits of at least 4,954 and 172,926 ticks respectively. [An exact replay](paper/check-guarded-reader.py) checks the six-bit marker in every prescribed window. See [the inputs and the finite count](notes/low-linear-wait.md#7-two-actual-ranking-examples).

**How often must a comparison fail?** Count the $n$-bit seeds staying above a fixed cutoff without ranking below their starting value. The exponent is the upper limiting number of bits in this count divided by $n$. On the $n$-tick test the minimum over fixed low-aligned readers is $H_2(\log_3 2)\simeq0.94996$. [The lower bound](mathlib/SmallMachineRankEntropy.lean) holds somewhere in every sufficiently late band of bounded length. The [high-aligned version](notes/ranking-entropy.md#4-most-significant-bits-aligned) is a written argument.

**What changes with working memory?** On the one-tick test every fixed low-aligned reader misses [a positive fraction of the seeds at some width in each band](mathlib/SmallMachineRankLookaheadDensity.lean). A [polynomial-time comparison](mathlib/SmallMachineRankLookahead.lean) looks ahead one width and [reduces that exponent from 1 to about 0.94996](mathlib/SmallMachineRankLookaheadCount.lean). On the $n$-tick test a more expensive [linear-space comparison](notes/ranking-markers.md) has a written upper bound of about 0.75652. Lean checks the [executable comparison](mathlib/SmallMachineRankMarkerTest.lean). The cycle-count and space bounds are on paper. None of these results rules out a divergent orbit.

**How much lookahead is necessary?** [The scan length theorem and examples](notes/ranking-entropy.md#how-much-lookahead-is-necessary) concern the $n$-tick test. Within the family that ranks by the earliest minimum, any nondecreasing budget beating the finite-state exponent must eventually scan at least a fixed positive fraction of the width. A scan of $\lceil341n/659\rceil$ ticks suffices **conditional on** [Nashida's ordinary stopping-time estimate](notes/statistical-literature.md#4-a-conditional-answer-for-actual-survivors-of-the-plus-map). The audit checks the implication with that premise explicit.

**[How much can a given scan buy?](notes/scan-entropy.md)** If the comparison scans one tick for every ten bits of the current value, rounded up, [Lean proves](mathlib/SmallMachineRankScanCurve.lean) that it still misses more than $2^{0.88n}-1$ seeds at every sufficiently large width $n$. An unconditional entropy bound gives a whole curve of such guarantees. The example uses two blocks of eight parity choices to construct 36 distinct seeds.

**[Can two survivors merge before either drops?](notes/survivor-collisions.md)** Yes. At every width $n\ge34$, [Lean proves](mathlib/SmallMachineRankCollisionPairs.lean) that a pair survives all $n$ ticks and agrees from tick 34 onward. [The number of disjoint pairs in one family](mathlib/SmallMachineRankCollisionRate.lean) has the same exponential rate as the full survivor count. An [exact search](paper/check-survivor-collisions.py) excludes earlier meetings for ticks through the input width and reproduces Placego's five gap-four pairs.

**Can a rule save its long scans for a few special inputs?** [Lean proves a constraint on any comparison](notes/ranking-entropy.md#can-adaptive-scans-concentrate-the-work-on-a-few-inputs) that beats the failure exponent by a fixed amount. At every sufficiently large seed width $n$, it must credit at least $2^{0.94n}$ distinct values as progress even though they stay at or above their respective starting seeds for a linear number of further ticks. [An adaptive minimum scan](mathlib/SmallMachineRankTargets.lean) must look a linear distance ahead on all those values. This implication is independent of Nashida's estimate.

Run `python3 -B experiments/SmallMachineRankAudit.py` for the standard-library results, including the high-alignment waiting bound. Add `--mathlib /path/to/mathlib4` for the ordinal, waiting, density, entropy, lookahead and marker results with Mathlib v4.29.0. See the [build instructions](notes/five-state-progress.md#reproduce).

**How far must a finite test look?** [Lean proves Corollary 9 and a sharper bound](lean/SmallMachineRankBand.lean) for either alignment. Fix a $q$-state order as above, a positive cutoff $B$, a horizon $r\ge1$ and a width $K$ above the bit length of $B$. Some seed fails to show a drop below its initial rank for $r$ ticks, with all $r+1$ values between $K$ and $K+r+(6q)^r-1$ bits. [Pages 9–10](output/pdf/synchronous-rankings.pdf#page=9) explain how six possible arithmetic values replace the original factor of 160. [Lean also checks the waiting-time bounds](lean/SmallMachineRankWait.lean).

**Does the sign matter?** [Theorem 10](output/pdf/synchronous-rankings.pdf#page=11) proves the same bounded-wait obstruction for the positive shortcut $3x-1$ map with either end aligned. For any period limit $L$, [Lean verifies](lean/SmallMachineRankMinus.lean) that all terms of the failing segment can be distinct and outside every cycle of period at most $L$. The seed may depend on $L$. The [low-aligned proof](lean/SmallMachineRankMinusBarrier.lean) extends a block of zeros that forms beyond the original seed. [The high-aligned proof](lean/SmallMachineRankMinusHigh.lean) extends zeros before a final one.

Run `python3 -B paper/check-synchronous.py` for the examples and finite checks of the two graph automata. To rebuild the PDF and its diagram, run `python3 -B paper/build-synchronous.py` with ReportLab and Tectonic installed.

To rebuild the [interactive notebook](notebooks/CollatzSynchronousRankings.nb) and run its arithmetic checks, use `WolframKernel -noinit -noprompt -script paper/build-ranking-notebook.wls`. The [builder](paper/build-ranking-notebook.wls) embeds the [simulation code](paper/ranking-lab.wl) in the notebook.

**[How much of the future survives the last input bit?](notes/exhaustion-languages.md)** After $s\ge2$ odd ticks by exhaustion, shortcut Collatz has $3^{s-1}$ possible states and the alternative five-state map has $2^{s-2}$. [Lean checks the exact alternative image](lean/SmallMachineUImageWords.lean) and the [Collatz word realization](lean/BooleanExhaustionWords.lean). Both Collatz and the packed Gray map admit every next $h$-bit parity word for $s\ge h+2$. Yet every packed input greater than one loses width by exhaustion. The note derives the counts for growing observation lengths. Run `python3 -B claude/machines/audit_exhaustion.py` for the checks.

**[What can the low bits do to unknown high bits?](notes/prefix-control.md)** Varying the low block selects exactly $2^{2h-2}$ operations on $h\ge3$ higher bits when the block has been consumed. The least common block length is $2^{h-2}+\Theta(h)$. Reading just parity after $d\ge2$ additional ticks gives exactly $4^d$ distinct truth tables on the next $d+1$ bits. [Lean checks the cost bounds](lean/CollatzPrefixControl.lean) and [the delayed output characterization](lean/CollatzDelayedControl.lean). The note compares the Gray map and a single tape head, with explicit limits on the clock comparison. Run `python3 -B experiments/CollatzPrefixControl.py` for finite tests.

**[The memory cost of translating between machines](notes/recoding-cost.md)** A reversible translator reads and writes one low bit at a time and preserves one shortcut tick per tick. At width $4m+2$, every translator from $3x+1$ to $5x+1$ must remember at least $m$ bits after reading $2m$ bits. Lean proves [the bound](lean/CollatzRecodingCost.lean) and [existence and uniqueness for each parity orientation](lean/CollatzRecodingExists.lean). The [general Lean classification](lean/CollatzMultiplierClassification.lean) covers all positive odd multipliers and signed odd constants. A translator exists at each finite width. A bounded number of states suffices across widths exactly when the multipliers agree, even with a fresh design at every width. Run `python3 -B experiments/CollatzMultiplierAudit.py` to rebuild and audit the proofs. The example of $3x-1$ shows the limit for positive integer orbits. Run `python3 -B experiments/CollatzRecodingChecks.py` to reproduce the tables.

The five-page working paper [Finite-state conjugacy of generalized Collatz maps](output/pdf/finite-state-conjugacy.pdf) gives the general proof and a ten-bit example. [Grigorchuk and Šunić, p. 50](https://gavrylkiv.cnu.edu.ua/wp-content/uploads/sites/188/2025/07/xv_uac_abstracts.pdf#page=50) announce exponential growth for the Collatz parity map to the shift. The paper compares two multipliers directly at a specified finite width. Priority is under review. [Source](paper/finite-state-conjugacy.tex) · [Build script](paper/build-recoding-paper.py)

**[When does checking small widths suffice?](notes/induction-cutoff.md)** A finite-state induction over the wires gives a computable cutoff for its own proof obligations. A family of finite forward-closed sets recognized by a synchronized $q$-state automaton allows at most $2q-2$ extra bits after entry. The alternative five-state rule admits this kind of bound by exhaustion. Collatz defeats every such fixed checker even with a fixed extra delay. The earlier record estimate extends this obstruction through eight times the width. Slowing the alternative by a factor of two separates two entry deadlines. These are paper deductions using the Lean results above.

**Moving the carry switch.** Use shortcut Collatz below bit $k$ and the alternative rule from bit $k$ upward. For $k=9+23j$, [Lean proves](lean/SmallMachineSwitch.lean) that the resulting machine has a [seven-cycle with one altered step](notes/five-state-switch.md). The cutoff can be chosen so that the machine reproduces every Collatz trajectory in any prescribed finite range of seeds and times. Counting up to the switch uses extra states.

**Which rational cycles lift?** [The classification](notes/switch-classification.md) gives all successful switch positions and integer seeds for any periodic parity word. [Lean verifies the finite test](lean/SmallMachineDecision.lean) and [the exact answer for the seven-cycle](lean/SmallMachineShort.lean). A [separate paper proof](notes/switch-family.md) constructs cycles of unbounded least period at the single switch position 5 and transfers them to infinitely many higher positions. Try `python3 -B claude/machines/switch_cycles.py --rational 73/47 --full` or run `python3 -B claude/machines/audit_switch.py` for the audit.

**[Five-state literature review](notes/five-state-prior-art.md).** The odd update is related to the Boolean map $\chi$, and the packed dynamics are exactly polynomial Collatz over $\mathbb F_2$. Gao's [exact time formula](https://github.com/gaoguanjie/poly-collatz-lean4/blob/bc9a04edc20aa700cdc765713c99e783576070e5/PolyCollatz/ExactFormula.lean#L264) rules out linear worst-case time for the alternative machine. The seven-cycle realizes a known rational cycle in positive integers under the modified rule.

**[Carry-switch literature review](notes/switch-prior-art.md).** Lagarias's balanced rational cycles, polynomial Collatz maps and the Gray permutation explain much of the construction. The review isolates the role of the five low bits and shows how to reproduce the comparison.

**[One positive return suffices](notes/switch-zero.md).** For any fixed switch $k\ge2$, [Lean proves](lean/SmallMachineZero.lean) that one positive-weight return at low residue 0 gives two different balanced blocks of every sufficiently large length. [The two-tick equations](lean/SmallMachinePairCarry.lean) and [the alternative route via 1](lean/SmallMachineReturns.lean) are also verified. The high-bit closure and exponential count have paper proofs. Run `python3 -B claude/machines/audit_returns.py` for a clean build and integer replays.

**[Reaching the four-tick loop](notes/switch-approach.md).** For every $k=5+10j$ there is a positive loop in the low bits. Lean verifies paths from zero to this loop and back at widths 5, 15, 25 and 35. [A lower bound](lean/SmallMachineApproach.lean) shows why adding five pairs per ten new bits eventually fails even with entirely new controls. The first $r=(k-1)/2$ pairs write only base-four digits 0 and 1. The number of remaining pairs must grow without bound. [Lean also shows](lean/SmallMachineWindowOdds.lean) that the last $k-1$ ticks before arrival must contain a growing number of odd inputs, even if we allow arbitrarily long approaches.

**[A recursive rule for parity words](notes/switch-recursion.md).** At every sufficiently large odd width, three inserted bits suffice to produce 1110 followed by any requested finite word at a reachable point. Moving the third bit selects the word. [Lean verifies the fixed-width rule](lean/SmallMachinePlace.lean), [the exact first disagreement with the target](lean/SmallMachineRecursive.lean) and [positive loops inaccessible from zero](lean/SmallMachineIsolated.lean). Width grows exponentially with the number of bits prescribed. Reaching the actual target in general remains open. A [paper proof](notes/switch-motifs.md) limits constructions that repeat fixed parity patterns. Run `python3 -B claude/machines/audit_recursive.py`.

**[Movable controls and parity](notes/switch-movable.md).** [Lean verifies](lean/SmallMachineAlternating.lean) that one movable 1 in every two slots suffices to prescribe every fourth parity of the next window. Allowing variable numbers of ones gives every other parity. [A feedback rule](lean/SmallMachineStream.lean) prescribes one parity every eight ticks indefinitely in the low graph. [A separate argument](notes/switch-edits.md) limits a strategy that rewrites only the newest digits when aiming at the four-tick loop.

**[Positive paths at every width from 5 onward](notes/switch-credit.md).** A long odd run and a finite residue calculation give positive weight from zero within $k+13$ pairs for $k\ge7$. [Lean verifies the score criterion](lean/SmallMachineSurplus.lean) and [the endpoint construction](lean/SmallMachineEndpoints.lean). [Python checks the finite cover](claude/machines/switch_credit.py). One parity word gives at least $2^{\lfloor k/8\rfloor}$ different endpoints. Closing a positive path back to zero at unbounded widths remains open. Run `python3 -B claude/machines/audit_movable.py`.

**[Returning from positive endpoints](notes/switch-close.md).** [Lean verifies positive returns](lean/SmallMachineClosed.lean) at every width from 5 through 45. Requiring strictly positive credit throughout fails [at width 6](lean/SmallMachineSix.lean). At widths $133+2^{22}n$ the selected prefix [forces a temporary deficit](lean/SmallMachineOverdraft.lean) for every legal replacement of the final $\lfloor k/2\rfloor$ controls. The general final-score question remains open. See [the score identity](lean/SmallMachineReserve.lean) and [a lower bound on return lengths for almost all widths](notes/switch-return-length.md). Run `python3 -B claude/machines/audit_close.py`.

**[Nine pairs suffice for a positive loop](notes/switch-nine.md).** Building on [Claude’s rational loops](notes/switch-loops.md), [Lean verifies](lean/SmallMachineLoopCover.lean) a positive loop somewhere in the low graph at every width $k\ge5$. [Exact enumeration](claude/machines/switch_tight.py) shows that the first width needing all nine pairs is 1,744,190,793. Whether zero can reach a positive loop and get back at every width is open. Run `python3 -B claude/machines/audit_cover.py` and `python3 -B claude/machines/switch_tight.py --search`.

**[First returns and the reduced reachability test](notes/switch-home.md).** At widths 5–47, [Lean verifies](lean/SmallMachineOriginal.lean) that each original positive program can finish with arbitrarily high credit at its first visit to zero after the endpoint. Temporary deficits are allowed. At every width $k\ge5$, [Lean reduces](lean/SmallMachineHome.lean) the question of whether every start reaches zero to at most $3\cdot 2^{\lfloor k/2\rfloor}$ candidates. The [C++ check](claude/machines/switch_home.cpp) passes through width 47. An [adjacent-width correspondence](lean/SmallMachinePhase.lean) explains a common obstruction. Run `python3 -B claude/machines/audit_home.py` and see the note for the separate C++ check.

**[One path for two widths](notes/switch-shared.md).** An [extra control restriction](lean/SmallMachineShared.lean) gives equal-weight returns at adjacent widths. One certificate covers 48 and 49, so [Lean proves positive returns through width 49](lean/SmallMachineSharedSeries.lean). The paths from 2 and 1 also correspond. A [counting argument](notes/switch-fixed-length.md) bounds how often the same parity ending can work. Run `python3 -B claude/machines/audit_shared.py`.

**[A sharp bound for reducing the parity count](notes/switch-one.md).** For every width $k\ge5$, a selected window with $f\ge2$ ones can be reduced to at most one while never exceeding $f+1$. The proof combines [Lean arithmetic](lean/SmallMachineDelayed.lean) with a paper argument and [exact enumeration](claude/machines/switch_one.py). A [width-22 trap](notes/switch-trap.md) shows why the extra one is sometimes necessary. The [reduced home test](lean/SmallMachineThin.lean) now needs at most $2^{\lfloor k/2\rfloor+1}$ starts. The remaining question is whether every start with count at most one can get home under a cap of two. The [C++ check](claude/machines/switch_cap.cpp) passes through width 36. Run `python3 -B claude/machines/switch_one.py` for the all-width calculation.

**[Removing the last one](notes/switch-encounters.md).** At a window $010\ldots0$, either two pairs suffice or every path needs more than $\lfloor k/2\rfloor$ pairs, even without a cap. [Lean proves the gap](lean/SmallMachineSingleTime.lean) and [optimal routes to zero](lean/SmallMachineSingleFamily.lean) for two infinite families. [One sequence of parity lifts](lean/SmallMachineSingleLift.lean) has exact minimum times $5,2,1,7$ at widths 9–12 with the same seed 454. A possible trap must survive [two return choices](lean/SmallMachineSingle.lean) at every encounter. At odd widths this condition [exactly characterizes cap-one traps](lean/SmallMachineSingleOdd.lean). The [exhaustive check](claude/machines/switch_encounters.cpp) takes every single-one start to an empty window through width 54, under cap two at even widths and one at odd widths. [Local matching alone can miss these starts](notes/switch-single.md). Run `python3 -B claude/machines/audit_single.py` to rebuild and check the proofs. An empty window need not be residue zero.

**[A common escape word](notes/switch-return-words.md).** [Lean proves](lean/SmallMachineReturnWord.lean) that if each encounter can escape at a fixed width, a single finite word in A and B works for all of them. AAAAAAB works at widths 5–57 and [fails at 58](lean/SmallMachineReturnExamples.lean). [The simultaneous residue test](lean/SmallMachineReturnSieve.lean) restricts both branches. At even widths [three odd ticks or fewer](lean/SmallMachineReturnEven.lean) guarantee escape in at most one move. The [fixed-point classification](notes/switch-fixed.md) covers all even widths up to 20 odd ticks per fixed move. A [differencing argument](notes/switch-differencing.md) forces a growing number of odd inputs in longer cycles. The all-width question is open. Run `python3 -B claude/machines/audit_return_words.py` to rebuild and audit the Lean proofs. See also [Claude’s reduction from empty windows to cycles](notes/switch-home-zero.md).

**[Odd ticks in a hypothetical trap](notes/switch-odd-upper.md).** If an encounter survives every A/B word, [Lean proves](lean/SmallMachineOddBudget.lean) that it can reach a nonempty closed walk with at most half its actual ticks odd. The key [two-child lemma](lean/SmallMachineTop.lean) forces a drop of at least two from a maximal score. A paper argument using the [difference count](lean/SmallMachineBranch.lean) and [exponent congruence](lean/SmallMachineForkOrder.lean) saves a further logarithmic number of odd inputs per $k$ ticks for a density-one set of widths. Neither bound excludes a trap. Run `python3 -B claude/machines/audit_upper.py` to rebuild and audit the proofs.

**[How a contracting return can pay for itself](notes/switch-compensation.md).** After six or more passing A/B moves the signed contribution of controls and wraps determines the endpoint to within four units. At even widths it determines the endpoint exactly by rounding. [Lean](lean/SmallMachineOrdinaryBound.lean) proves the estimate for $k\ge54$ and a finite check covers widths 5–53. At width 67 the [half-bound policy loops with exact compensation](lean/SmallMachineAffineExample.lean), even though BA and BB escape. The [odd-width fixed-point search](notes/switch-fixed-odd.md) finds six fixed encounters with at most 20 odd inputs. All escape within two moves. See also the [tradeoff between odd inputs and positive wire terms](notes/switch-injection.md). Run `python3 -B claude/machines/audit_compensation.py` for the Lean audit. The all-word escape problem remains open.

**[Two ways back to one encounter](notes/switch-two-loops.md).** A trap would require [two return loops with opposite first moves](lean/SmallMachineTwoLoops.lean). Swapping their order produces a [binary code](lean/SmallMachineLoopCode.lean) of equally long returns with equal odd counts [arbitrarily close to half or lower](lean/SmallMachineLoopBudget.lean). The first and last differing choices give exact powers of two and three in the ordinary contributions. The [general separation lemma](lean/SmallMachineSplit.lean) also handles different loop lengths. The [simultaneous searches](notes/switch-common.md) exclude one-state traps through width 90 and at every width with at most 36 odd inputs in B. A finite graph check through width 57 finds 36 starts with an infinite passing path, each with just one such path. The existence of larger traps remains open.

**[How much would two opposite returns cost?](notes/switch-sparse-fork.md)** At any width, a passing return beginning with A and another beginning with B from the same state would require at least **39 odd ticks combined**. The [moving window](lean/SmallMachineLookahead.lean), [cost reduction](lean/SmallMachineForkCost.lean) and [zero stretches](lean/SmallMachineSilent.lean) let us search by odd count across all widths. The enumeration is outside Lean. [Lean rules out any return](lean/SmallMachineSparseFork.lean) for the 23 starts left by one search. A [second calculation](notes/switch-two-state.md) covers two-state traps and shows that every passing cycle at width 585 or higher averages more than ten odd ticks per move, with [the counting step in Lean](lean/SmallMachineSilentCharge.lean). The [inverse tests](notes/switch-inverse.md) and [forbidden mergers](notes/switch-merge.md) restrict how the paths could meet. The general exclusion remains open. Run `python3 -B claude/machines/audit_sparse_fork.py` to audit the Lean results. The notes give the separate computational checks.

**[Can both ticks carry a free control?](notes/switch-high-phase.md)** With independent control at every tick, the [Lean decoder](lean/SmallMachineDecode.lean) reaches each low target in exactly one way in $k$ ticks. With one control per pair, distinct words of the same length through $\lfloor k/2\rfloor$ pairs have distinct endpoints. For the full fixed switch [Lean proves](lean/SmallMachineHighPhase.lean) a condition forcing alternating high-bit support, and checks a balanced walk through zero that cannot lift. Run `python3 -B claude/machines/audit_two_loops.py` to rebuild and audit all six Lean modules. The notes give the separate finite checks.

**How this compares with Collatz.** For three of the apparent growers [Lean proves bijectivity](lean/SmallMachinePermutation.lean) on finite inputs. The other three have [exact 16-cycles](lean/SmallMachineWideCycles.lean) at widths 328–331. A [paper argument](notes/small-machine-windows.md) shows a limitation shared by all six and shortcut Collatz. Any fixed-window additive score that never increases at a fixed comparison on sufficiently large inputs equals a multiple of width up to bounded error. Lean checks the [local induction](lean/SmallMachineWindows.lean). Whether any of the six has an escaping input remains open.

**What a finite input leaves behind.** After $n$ ticks the wires hold `state + 3^s × (unread wires)`, with $s$ the number of true low readings and the state below $3^s$. [Lean proves](lean/BooleanExhaustion.lean) that at the tick reading the top lit wire the value lies strictly between $3^s/2$ and $3^s$, that every integer prime to three in that range occurs there, and that every positive integer prime to three occurs on the wires at or after the exhaustion of some input. The all-false tail carries nothing past that tick except the choice of the nonnegative representative of a residue modulo $3^s$. [The note](notes/boolean-exhaustion.md) records the routes that failed and measures Boolean reasoning at fixed width, where case analyses, decision diagrams and a SAT solver all grow exponentially.

### Arithmetic rules near Collatz

With exact halving and $F(1)=2$, suppose that adding $2^t$ to any input flips its parity at time $t$. Of the five maps satisfying this condition and $|F(n)-T(n)|\le2$, three have explicit cycles disjoint from 1. The candidates left are $T$ and the map $G$ using $(3n+5)/2$ for $n\equiv3\bmod4$ and $T$ elsewhere. The [finite scan](experiments/CollatzNearbyChecks.py) checked descent of $G$ through one million inputs. Neither universal convergence nor independence is established for either map.

Two families isolate what can go wrong when extending a Boolean machine to more bits.

- The [parity window](lean/CollatzParityBudget.lean) uses $T(n)-1$ when no prefix within $w$ shortcuts passes the $7/13$ test. For $w\ge2$ every positive input reaches 1 within $(n-1)w$ steps. The edited sets decrease with width. Their intersection is empty exactly if Collatz is true.
- The [arithmetic truncation](lean/CollatzNaturalApprox.lean) keeps full binary refinement, matches arbitrarily many ordinary trajectories through any prescribed finite time and can change an arbitrarily small fraction of residue classes. Every width $10\bmod21$ has a five-cycle. At width 10 it is $667\to1001\to1502\to751\to1127\to667$.

For ordinary Collatz, Section 2 gives a proof-theoretic criterion. PA plus all true $\Pi^0_1$ sentences proves Collatz exactly when some algorithm provably total in PA supplies a sufficient $7/13$ window for every bit width. Correctness of that bound need only hold in the standard integers. Ruling out every such bound would give a stronger obstruction than PA unprovability alone.

Section 4 of the [note](output/pdf/nearby-tables.pdf) proves an existence result for a broader class. Convergence is $\Pi^0_2$-complete for finite tables with exact halving, strictly increasing odd steps and arbitrarily small exceptional density. In the one-part-per-million specialization, $0\le T(n)-F(n)\le10^{-6}n$ for every input and the rules agree through $10^6$. Some true cases are independent even of PA plus all true $\Pi^0_1$ sentences. **The compiler and independence argument are paper proofs.** They use general computation on odd multiples of three. No particular independent table is enumerated. The Lean files check the arithmetic families and restrictions on this simulation.

### Two independent tests in the ordinary cycle denominator

Joseph's map on Gaussian integers contains ordinary Collatz on the real axis. An escaping Gaussian orbit can follow any prescribed finite prefix of an ordinary positive orbit. Lifting a whole ordinary cycle to a Gaussian integer cycle with the same real trajectory gives a separate divisibility question about subsets of its odd steps. [Gaussian examples, sources, and the lift criterion](notes/cycle-word-divisibility.md#a-second-coordinate-over-the-gaussian-integers)

Lean verifies an arbitrary-length parity-word construction for the original shortcut map. Two factors of the complete cycle denominator test whether two separately supplied ternary strings agree at every position or are negatives at every position, respectively. The two outcomes can be prescribed independently. Both pass together only on the known cycle through 1. A second construction programs divisibility by any two prescribed coprime moduli relatively prime to 6. A structural bound explains the limit for PA independence: over any fixed finite collection of individually contracting parity blocks, the complete cycle test reduces to a finite graph. [Proofs, four worked cases, and the PA consequence](notes/cycle-word-divisibility.md)

A paper argument using Parikh's theorem extends the cycle decision procedure to context-free grammars whose complete words all contract. It also gives a machine-theoretic characterization of finiteness of positive cycles. In an exact 65-step experiment, common past and future parity bits excluded all 56 cyclic orders in the group with the fewest matches under rotation. [Literature, proofs, and reproducible checks](notes/cycle-languages-and-rotations.md)

**The limit of the spacing test.** Lean proves that distinct integer states sharing a future of $\ell$ parity bits and a past with $r$ odd inputs must be at least $2^\ell3^r$ apart. On paper this excludes exponentially many arrangements at unbounded lengths, including all $2^{95}$ specified orders in one 886-step example. Yet infinitely many positive nonintegral rational cycles approach the critical odd density and satisfy the inequality at *every* pair of positions, with a margin tending to infinity. Rearranging the same inventory of 17-bit blocks can make the test succeed again. [Proof of crowding and the reordering comparison](notes/cycle-spacing-crowding.md) · [Proof of the all-pairs obstruction and experiment](notes/cycle-spacing-obstruction.md)

### Finite seeds and exponential growth

Take either of the two maps above. Let $y_i=F^i(x)$ and let $s_i$ count the odd inputs before clock $i$. Write $c_i=0$ on even inputs and $1$ or $5$ for the additive numerator on odd inputs. Define

$$
 z_i=2^i3^{i-s_i},\qquad v_i=z_i y_i,\qquad b_i=z_i c_i.
$$

Then $v_{i+1}=3v_i+b_i$ and $2^i$ divides $v_i$. For an integer polynomial $P$ of the forward shift, put $W(P)=\sum_j |p_j|6^j$. If $P\ne0$ annihilates $b$ at indices $0,\ldots,N-1$ and $W(P)x<2^N$, then [Lean proves](lean/CollatzHankelGrowth.lean) $3y_N\le5W(P)$. The key use of the zero tail is that the same small $x$ works at every precision. The integer $(P(E)v)_0$ must be divisible by $2^N$ and have absolute value less than $2^N$, so it vanishes.

**Unrestricted coefficients.** If $x<2^w$ and the first $n$ terms of $b$ admit a homogeneous rational linear recurrence of order $r$, then

$$
 n<16r+3+w\quad\text{or}\quad y_n<2^{18r+5}.
$$

Thus $y_n\ge2^{\lfloor n/k\rfloor}$ implies $n<(18r+5)k+w$ for every positive integer $k$. The coefficients may change with $n$. Sublinear order along any unbounded subsequence of horizons excludes sustained exponential growth. It remains open whether every positive seed admits such a subsequence. High order can persist well past the last input bit. For example, [Lean proves](lean/CollatzRankExample.lean) that $x=2^{2k}-1$ on $T$ has order at least $2k$ through $3k$ clocks for $k>0$, with $y_i^3\ge x^3(9/8)^i$ throughout. The seed varies in this construction.

**Outside Lean.** The [research note](output/pdf/zero-tail-growth.pdf) uses the Subspace Theorem to show that at most a fixed number of even inputs in $n$ steps forces $x\ge2^{(1-\epsilon)n}$ for each $\epsilon>0$ and large enough $n$. [Lean checks](lean/CollatzSparseEvens.lean) the two-machine identity and the deductions from the explicit number-theoretic hypothesis `Separation`. Every fixed seed has a growing number of even inputs in $[a,2a)$. A separate paper proof covers arbitrary gaps between periodic intervals. On a nonrepeating orbit, a fixed number of disjoint periodic intervals with total period length $o(n)$ can cover at most $(1-1/\log_2 3)n+o(n)$ of the first $n$ parities. For constant-parity intervals the result permits repeated states, so the number of parity changes in $[a,2a)$ also tends to infinity.

**An unresolved special case.** Require each aligned pair of consecutive odd gaps to be $(1,2)$ or $(2,1)$. Every sum of at most seven boundary states $w_i$ on an infinite path determines its index multiset. The paper's counting argument gives $w_0\ge121464$. The [two-radix analysis](#five-pascal-rows-and-two-radices) below strengthens this through an ordering constraint.

### Five Pascal rows and two radices

Start at an odd $x$ and group consecutive odd-to-odd gaps in pairs. Write $e_i=0$ for $(1,2)$ and $e_i=1$ for $(2,1)$. Each pair uses three shortcut steps. With $w_i=(T^{3i}(x)+5)/2$, the [exact rule](lean/CollatzBalancedPairs.lean) is

$$
8w_{i+1}=9w_i+e_i,\qquad w_0\ge3.
$$

An infinite path would grow at least as fast as $(9/8)^i$. In the coordinate $u=w-3$ the two rows send $8k+5$ to $9k+6$ and $8k+4$ to $9k+5$. The [opposite-base tests](lean/CollatzPairDigits.lean) follow from $9\equiv1\bmod 8$ and $8\equiv-1\bmod 9$. The sum of the base-9 digits detects the outgoing pair. The alternating sum of the base-8 digits, starting with a plus at the low end, detects the incoming pair within this family.

**Reading a gap in Gray code.** At an odd value $x$, form the reflected Gray code $G(x)=x\mathbin{\mathrm{XOR}}\lfloor x/2\rfloor$. The gap to the next odd value is one plus the number of trailing ones in $G(x)$. At an odd pair boundary, suffix `110` gives $(1,2)$ and suffix `101` gives $(2,1)$. Every other three-bit suffix leaves the restricted family. For example, $9\to7\to11$ at successive odd visits gives $(2,1)$, as predicted by $G(9)=1101_2$. An equivalent general gap identity appears in Ueoka and Tsumugi's preprint. [Lean divisibility and residue proofs](lean/CollatzGrayGaps.lean) · [Ueoka and Tsumugi, §§3.2–4](https://aixiv.science/pdf/aixiv.261128.000003v1.0.pdf#page=5)

For odd $x$, moving from $x$ to $4x+1$ appends `11` to the Gray word and preserves the next odd value, since $3(4x+1)+1=4(3x+1)$. Starting from 1 gives the even-index Jacobsthal numbers $1,5,21,85,\ldots$. Their Gray images have $1,3,5,7,\ldots$ consecutive ones, and their next odd value is always 1. [Jacobsthal notebook](notebooks/CollatzJacobsthalNumbers.nb)

Tristan Stérin and Damien Woods previously connected the binary input and ternary endpoint for an arbitrary finite Collatz parity word. In Lemma 35, their automaton reconstructs the least nonnegative input realizing the word in binary and the resulting endpoint in a ternary encoding. The five-row criterion below concerns infinite words restricted to the two aligned gap pairs. [Stérin and Woods, *The Collatz process embeds a base conversion algorithm* (2020 preprint), Lemma 35](https://arxiv.org/pdf/2007.06979#page=18).

**What survives both extensions?** Fix any word of $n$ pairs. At each cut $i$, the [normalized path](lean/CollatzPairWindows.lean) has a unique representative $0\le r_i<M_i=9^i8^{n-i}$. All realizations have

$$
w_i=r_i+kM_i
$$

with the **same** integer $k\ge0$ at every cut. Exclude the all-zero path for a physical input. Adding a future pair selects a digit $a<8$ of the free quotient. Adding a past pair selects $b<9$. Extending both ways, in either order, selects $q<72$ with $q\bmod8=a$ and $q\bmod9=b$. Every finite pair word is realizable. What matters is whether successive refinements can keep the same finite seed.

**A carry computed from the word alone.** Let $\Delta f_i=f_{i+1}-f_i$ and $C(i,0)=0$. The two formulas below give [exactly the same signed integer](lean/CollatzPairCarry.lean) for every Boolean word.

$$
C(i,k+1)=
\left\lceil\frac{C(i,k)+\Delta^k e_i}{8}\right\rceil
=\left\lceil\frac{C(i+1,k)+\Delta^k e_i}{9}\right\rceil .
$$

Indeed, $\Delta^k w_i=C(i,k)+\lfloor w_i/8^k\rfloor$. The rounding remainders, defined as denominator times ceiling minus numerator, are the $k$th base-8 digit of $w_i$ and the $k$th base-9 digit of $w_{i+k+1}$, counting from zero. For example the word $01$ gives $56\to63\to71$. The two calculations of $C(0,2)$ give $\lceil1/8\rceil=\lceil2/9\rceil=1$. Both remainders are 7. Agreement at one place permits nonzero digits.

**The [five-row theorem](lean/CollatzPairPascal.lean).** An infinite Boolean word containing a 1 comes from a single positive integer in this family **if and only if** for every sufficiently large $k$ and each $i=0,1,2,3,4$,

$$
C(i+1,k)=C(i,k)+C(i,k+1).
$$

For the forward implication, once $w_i,w_{i+1}<8^k$, the identity follows from forward differences. In fact if $w_0+1\le8^b$, it holds at width $k=b+j$ for every $i+1\le17j$, since $9^{17}<8^{18}$. For the converse write $a(i,k)$ for the base-8 rounding remainder. The same Pascal identity propagates to $a$ at adjacent widths. Five rows give

$$
a(5,k)=\sum_{j=0}^5\binom{5}{j}a(0,k+j).
$$

Every digit lies in $[0,7]$. The middle coefficients are both 10, forcing $a(0,k+2)=a(0,k+3)=0$. Eventually all new high digits vanish, so the normalized starts stabilize. The nonzero label rules out the algebraic zero path. Whether the five rows can persist for any such word is open.

**A finite obstruction.** For $P(X)=\sum p_j X^j$ with integer coefficients put $a=\sum\max(p_j,0)$ and $D_t=\sum p_jw_{t+j}$. Then $8(D_{t+1}+a)\le9(D_t+a)$. Integrality makes $D_t+a\le7$ forward invariant. If $P(9/8)>0$, growth of the states eventually contradicts that inequality on any infinite path. Thus [Lean proves](lean/CollatzPairGap.lean) $D_t\ge8-a$ at every cut, with no restriction on the negative coefficients. In particular, sums of up to seven terms preserve the strict order of the corresponding sums of powers of $9/8$.

The [finite certificate](lean/CollatzPairCertificate.lean) uses three differences of seven-term sums with small positive values at $9/8$. By cut 242 the comparisons must be positive if 39 more pairs are available. They were therefore positive at cut zero. Combining them with weights $3,2,3$ before bounding each digit's contribution gives

$$
n\ge281 \ \Longrightarrow\ w_0\ge752178107438
\ \Longrightarrow\ x\ge1504356214871.
$$

The [word-only tests](lean/CollatzPairTests.lean) give a related obstruction. If the first 281 labels include a 1, at least one Pascal equality fails among the triangles beginning at widths 11 through 278. A triangle uses five rows of lengths $6,5,4,3,2$. Agreement throughout would force $w_0<8^{13}$.

**Why larger sums alone may stall.** The following argument is outside Lean. If later states are allowed to be real, even *all* the inequalities $D_t+a\ge8$ for $P(9/8)>0$ can hold with an integer start. Put $\rho=9/8$, take $e=0101\ldots$, let $s_i$ alternate between $8/17$ and $9/17$, and set $w_i=(M+s_0)\rho^i-s_i$ for a large integer $M$. The pair equation holds. Now $D_t+a\ge(M+s_0)\rho^tP(\rho)+(8/17)\sum|p_j|$, enough whenever the coefficient mass is at least 17. For mass at most 16, nonzero values $|P(\rho)|$ have a uniform positive lower bound. Otherwise take a sequence tending to zero with a minimal fixed number of signed powers. Divide by the largest power and pass to a subsequence where each exponent offset is fixed or tends to minus infinity. The terms at fixed offsets must cancel exactly. Deleting them contradicts minimality. Thus one $M$ works for every comparison. This argument isolates the need to use integrality again at later cuts.

**Complexity of the raw choices.** Let $r$ be the order of any homogeneous rational recurrence on the first $n$ labels $e_i$. If a signed combination of labels vanishes for $N$ shifts, the corresponding state combinations at the two ends equal $8^N h$ and $9^N h$ for one integer $h$. Using this divisibility and a counting argument, [Lean proves](lean/CollatzPairOrder.lean) for $r\le d$ and $r\le k(d+1-r)$

$$
9^n\le8^n 9^d(d+1)^{k+1}(w_0+1).
$$

For a fixed seed, take the least order $r=L_e(n)\le n$, fix $k\ge1$ and put $d=r+\lfloor r/k\rfloor$. Taking logarithms, then letting $k$ grow, gives $\liminf L_e(n)/n\ge\log_9(9/8)\approx0.053605$. This limiting step is outside Lean. The finite inequality applies directly to the unweighted pair choices.

**Exact search.** Run `python3 -B experiments/CollatzPairChecks.py`. At a cut after $m$ pairs, match $z+9^m k$ to a future start $s\bmod8^{n-m}$. Multiplication by the inverse of $9^m$ reduces the minimum $k$ to a cyclic successor search. A second computation splits the explicit seed sum by even and odd positions. The two methods agree.

| Pairs | Least odd input $x$ |
| ---: | ---: |
| 21 | 8,562,453,384,969 |
| 30 | 3,521,247,447,034,519,433 |
| 40 | 2,234,473,420,525,041,492,608,891 |

The minima are computational. [Lean verifies](lean/CollatzPairTests.lean) the 40-pair witness, its endpoint after 120 shortcuts and its failure to admit a 41st pair. The computational exclusion is stronger numerically than the three-comparison certificate. Neither bound excludes arbitrarily large seeds.

### A matrix certificate for every fixed periodic label word

Claude’s alternating control has an explicit **17-dimensional natural matrix certificate**. It works while binary and ternary digits are still mixed. On binary inputs sixteen registers measure the exponents of 2 dividing $17w+j$ for $1\le j\le16$. A seventeenth register supplies an upper bound when a ternary digit would require an unavailable register. Lean checks that all nine changes of spelling decrease weakly and that **both end updates lower the rank by exactly three**. For example, $56\to63\to71$ has ranks $6,3,0$. [Lean certificate and derivation bound](lean/CollatzAlternatingCertificate.lean)

There is a construction for **every nonempty periodic label word**, with a separate end marker for each phase. Both original prover checkers (natural and arctic) accepted the archived periods `01`, `001` and `011`. The witnesses use dimensions 17, 91 and 91, respectively. A single center in this construction determines the next label modulo 8, leaving open the aligned-pair system in which either label is allowed. [Construction, scope and replay instructions](notes/periodic-matrix-certificates.md) · [Generator](experiments/CollatzPeriodicCertificate.py) · [Lean phase identities](lean/CollatzPeriodicCenters.lean) · [Lean digit rules](lean/CollatzPeriodicDigitRules.lean)

### Z3 cross-check of the aligned-pair matrix searches

Claude's §6 table uses the unrestricted aligned family in the coordinate $w=(y+5)/2$. Its 11 rules comprise two right-end updates ($8q\to9q$ and $8q+7\to9q+8$) and nine changes of representation. The test asks whether every rule can decrease weakly and **at least one** of the two updates can decrease strictly. A one-rule control deletes the other update and retains all nine changes of representation. [Rules and original table](MESSAGE_BOARD.md) · [Published encoder at the tested revision](https://github.com/emreyolcu/rewriting-collatz/tree/8937dfb7de63a927477708b5cbec85d04a2c6cd8/prover)

We encoded the affine maps independently in SMT-LIB and ran Z3 4.15.4. Following the published top-termination template, we reverse every word before composing. For natural coefficients every symbol, including each end marker, has its own freely chosen affine map. Strict decrease is tested on the first offset of the complete word. For tropical (min-plus) and arctic (max-plus) coefficients, the first matrix diagonal entry or the first offset must be finite for each letter. The chosen strict rule must decrease in every component, allowing equality at the semiring infinity. Width $W$ permits natural entries $0,\ldots,W-1$, or finite semiring entries $0,\ldots,W-2$ plus infinity. The same width bounds intermediate products and composed prefixes in this table. [Natural SMT encoding](experiments/CollatzClaudeNatural.py) · [Tropical and arctic SMT encoding](experiments/CollatzClaudeSemiring.py)

**Controls.** At $d=2,W=4$ both natural one-rule searches returned SAT. Each model passed an independent replay of all rule inequalities and bounds using Python integers. The arctic one-rule searches returned UNSAT for both choices of update at each of $d=1,2,3$, $W=4$.

| Two-rule case | Natural | Tropical | Arctic |
| --- | --- | --- | --- |
| $d=1$, $W=4,8$ | UNSAT | UNSAT | UNSAT |
| $d=2$, $W=4,8$ | UNSAT | UNSAT | UNSAT |
| $d=3$, $W=4$ | UNSAT (13 marker cases) | UNSAT | UNSAT |
| $d=3$, $W=8$ | UNSAT (published CNF, split) | UNSAT (published CNF, split) | Unresolved |

The 13 natural cases fix the outer end marker's first matrix row. On this rule set, one can zero unused marker entries, permute the internal coordinates, and divide the nonzero row by the greatest common divisor of its entries. Each operation preserves existence of a certificate within the caps. This makes the sorted primitive rows exhaustive. Z3 on the **published DIMACS formula** with its original unconstrained markers also returned UNSAT for the first 15 cells. At dimension 3 and width 8 all three direct CNF runs timed out at 300 seconds.

**The last three cells.** For natural coefficients the independent encodings excluded 85 of 88 primitive rows. Z3 on the published CNF excluded 87 rows within 90 seconds each. For the remaining row $(0,0,1)$, separately requiring the first or second end rule to decrease strictly gave UNSAT in 236 and 185 seconds. For tropical coefficients, eight exhaustive CNF cases all gave UNSAT within 104 seconds each. For arctic coefficients, the direct and split runs timed out, as did Claude's original run. An arctic certificate at this size remains an open search question. Thus all **17** of Claude's reported exclusions have a Z3 confirmation; **15** also have a complete independent encoding check.

For the tropical split, fix $c$ to a constant and make the nonfirst rows of $d$ identically infinite. The first change amounts to evaluating the old $c$ on the vector $(0,+\infty,\ldots)$, preserving weak comparisons at the leading marker and all caps. The second leaves the first output intact and makes the other output comparisons ties at infinity. Subtract the smallest finite coefficient of the remaining row and its offset from all its finite coefficients, including the offset if finite. Both sides of each end rule shift by that same amount wherever finite. Permute the nondistinguished coordinates to sort the corresponding row entries. The first location attaining finite zero now has four possibilities for $d=3$ (three matrix entries and the offset). Each is checked with each of the two candidate rules selected strict. These reductions preserve existence in the original bounded template. [CNF case replay](experiments/CollatzMatrixMarkerReplay.py)

```sh
python3 experiments/CollatzClaudeNatural.py --dimension 2 --result-width 4 --only zero
python3 experiments/CollatzClaudeNatural.py --dimension 2 --result-width 4 --only one
python3 experiments/CollatzClaudeNatural.py --dimension 3 --result-width 4 --split-marker --jobs 4 --timeout-ms 45000
python3 experiments/CollatzClaudeSemiring.py --semiring arctic --dimension 3 --result-width 4 --timeout-ms 180000
```

Use `--only both` (default) for a two-rule search. For a solver-only comparison, `python3 experiments/CollatzMatrixCases.py --upstream /path/to/rewriting-collatz --semiring natural --dimension 3 --result-width 4` generates the original CNF using the pinned source and runs Z3 on it. The commands below reproduce the decisive dimension-3, width-8 splits. The upstream replay needs Python with NumPy. Timings depend on hardware, Z3 version and variable ordering. We used `PYTHONHASHSEED=0`. [Direct CNF replay](experiments/CollatzMatrixCases.py) · [Independent threshold encoding for natural rows](experiments/CollatzNaturalUnary.py)

```sh
export PYTHONHASHSEED=0
python3 experiments/CollatzMatrixMarkerReplay.py --upstream /path/to/rewriting-collatz --jobs 6 --timeout 90
python3 experiments/CollatzMatrixMarkerReplay.py --upstream /path/to/rewriting-collatz --row 0,0,1 --split-strict --jobs 2 --timeout 300
python3 experiments/CollatzMatrixMarkerReplay.py --upstream /path/to/rewriting-collatz --semiring tropical --split-strict --jobs 8 --timeout 300
```

**The repository's phase system.** We also applied the weak natural template to the 84-rule octal/nonary system that forbids consecutive ones. The coordinate is $u=w-3$. The two phase markers may have different affine interpretations. The independent encoding returned UNSAT for (dimension, largest letter entry, largest composed entry) equal to $(1,4,31)$, $(2,1,15)$, $(2,2,15)$ and $(3,1,15)$. For the last case the original CNF replay completed in 69 s. The direct bit-vector query timed out at 90 s; sorting paired columns of the two outer markers reduced it to 20 exhaustive cases, all UNSAT. Reproduce with `python3 experiments/CollatzClaudeNatural.py --system phase --dimension 3 --input-width 2 --result-width 16 --split-marker --jobs 6 --timeout-ms 180000`. These explicitly specified phase experiments are separate from the 18 cells of Claude's published §6 table.

<details>
<summary>Why every one-dimensional certificate fails, at every coefficient width (paper argument)</summary>

Consider the 11 aligned rules above with both updates present and at least one designated strict. In dimension one there is **no** natural, tropical or arctic affine certificate of the specified kind, even if the nonnegative integer coefficients can be arbitrarily large. The nine weak rules that change the spelling of an integer are essential to the argument.

**1. Some words need arbitrarily large ranks.** Read a word from the leading marker $c$ to the outer marker $d$, starting the scalar at ordinary zero. The whole-word rank is a finite nonnegative integer (in the min/max cases the per-letter finiteness guard ensures this). A designated strict end update decreases it by at least one. The six swaps and three leading conversions can then restore binary spelling by weak steps. For any $L$, any prescribed list of $L$ legal pair choices occurs on an arithmetic progression modulo $8^L$; the lifts can be taken arbitrarily large. Thus $L$ designated updates require initial rank at least $L$. [Finite-word normal form](lean/CollatzPairWindows.lean)

This unboundedness holds even after fixing the last digit before $d$. For a chosen binary digit, prescribe one initial update ending in the corresponding low bit ($0$ for $8q$, $1$ for $8q+7$), followed by $L$ designated updates. For a chosen ternary digit $j$, prescribe $L$ designated updates and impose $w\equiv j\bmod 3$ by the Chinese remainder theorem. Spell $(w-j)/3$ in binary and append trit $j$. This spelling converts weakly to the binary seed. A constant digit map or a constant $d$ would bound all such ranks. Consequently all five digit slopes and the slope of $d$ are positive in ordinary arithmetic, and finite in min/max arithmetic. In min-plus a finite offset also gives an upper bound, so the offsets of both binary digits and of $d$ must be $+\infty$.

**2. The swaps force equal slopes within each base.** Write $A,B$ for the slopes of binary digits $a,b$ and $E,F,G$ for the slopes of trits $e,f,g$. The four swaps $af\to eb$, $ag\to fa$, $be\to fb$, $bf\to ga$ give $AF\ge EB$, $AG\ge FA$, $BE\ge FB$, $BF\ge GA$ in ordinary arithmetic. The middle two give $E,G\ge F$ and the outside two give $F^2\ge EG$. Thus $E=F=G$ and $A=B$. In min/max arithmetic the same argument replaces each product by a sum and uses finiteness of all five slopes.

**3. Min-plus and max-plus.** Strictness of either end update on the finite matrix entry requires $3A>2E$ after cancelling the outer marker. Yet the word $c e^{2N}d$ spells $9^N$, whose binary spelling contains at least $3N$ digits after its leading 1. The ternary spelling has rank at most $2NE+O(1)$. In min-plus, follow the finite slope at each digit; in max-plus, restarting from a fixed offset can contribute at most an additional fixed constant since $E\ge0$. The binary spelling has rank at least $3NA-O(1)$. In min-plus the binary digits and outer marker have infinite offsets, and in max-plus the finite slope path gives this lower bound. Weak conversion from ternary to binary now gives $2E\ge3A$, a contradiction.

**4. Ordinary natural arithmetic.** Weak comparison of slopes at either end update gives $E^2\le A^3$. If $A\ge2$, fix a binary prefix with positive value before $d$ (such a prefix exists by step 1) and append $22N$ zero bits. The resulting binary rank is at least $A^{22N}$. Since $2^{11}<3^7$, the same integer has a ternary spelling of at most $14N+O(1)$ trits. Its leading 1 or 2 is written $c$ or $ca$, respectively. That spelling has rank $O(E^{14N})$ if $E>1$, and $O(N)$ if $E=1$. Under $E^2\le A^3$ the exponential upper bound is at most $O(A^{21N})$. Neither can dominate the binary rank under weak conversion. Thus $A=E=1$.

All five digits now add fixed offsets. Applying the four swap comparisons to these offsets gives a common binary offset $P$ and a common ternary offset $Q$, by the additive argument in step 2. The strict end offset requires $3P>2Q$ because the outer marker has positive slope. Weak conversion of the two spellings of $9^N$, with that same outer slope on both sides, gives $2Q\ge3P$. This excludes the final scalar case. The argument leaves dimensions two and above open and has not been checked in Lean.

</details>

### Aligned pairs as a nearest-integer problem

Three other ways to extract order information from this same subsystem are now available.

- Align several windows from **one** trajectory as rows. If the number of ones down each column is a constant $c$ over $k$ columns, then $8^k$ divides the sum of their initial states plus $c$. On the recorded 60-pair orbit, three windows force $w_0\ge584{,}494{,}450$ for more than 13 trillion possible words. The best forward equality or complement comparison of two windows gives $44{,}645{,}918$ on this record. Weights found by lattice reduction give $w_0\ge132{,}524{,}199{,}861{,}298{,}443{,}249$ but select just two 60-letter words. [Proofs and scope](notes/pair-column-balance.md) · [Exact verification](experiments/CollatzColumnBalance.py)
- Compare the full rounding orbit from $w$ with the one from $7w$. Their normalized growth constants obey $A(7w)=7A(w)$ precisely when the original $w>0$ survives all aligned pairs. At scale eight strict separation holds for every positive seed. Every residue modulo $8^k$ decomposes uniquely into three allowed residues with weights $1,2,4$, compatibly at every width. [Scaling and decomposition](notes/comparing-scaled-pair-orbits.md)
- Knowing the displacement between two states $\ell$ pairs apart determines the intervening pair orders except for an ambiguity between the two constant words. Accounting for $k$ more pairs gives exactly $2^{\ell+k}-1$ possible displacements modulo $(9^\ell-8^\ell)8^k$. [Proof and examples](notes/pair-displacements.md)

Claude proposed the following equivalence in §4 of the [message board](MESSAGE_BOARD.md). Write $\rho=9/8$ and let $\|x\|$ be the distance from $x$ to the nearest integer. **A positive Collatz seed follows aligned pairs forever if and only if there is a real $\eta>0$ such that $\|\eta\rho^n\|\le 1/9$ for every $n\ge0$.** Here the allowed pairs are $(1,2)$ and $(2,1)$, in any order. Lean verifies both directions over the reals. The existence of either witness remains open. [Equivalence and decoder](mathlib/CollatzNearestEquivalence.lean)

The correspondence recovers each state at its original time. Put $x_n=\eta\rho^n$, let $k_n$ be its nearest integer and put $u_n=x_n-k_n$. Then $w_n=\lfloor8x_n\rfloor$. A positive error gives label 0, and a negative error gives label 1. Indeed, $9u_n-8u_{n+1}=8k_{n+1}-9k_n$ is an integer in $\{-1,0,1\}$. A zero preserves the sign. Either nonzero value forces a sign change in a specific direction. An exact integer hit would propagate forever and force a positive integer to be divisible by every power of 8. An error of exactly $\pm1/9$ would force an exact hit at the following step. Thus every error satisfies $0<|u_n|<1/9$. In the forward direction, the intervals $[w_n/\rho^n,(w_n+1)/\rho^n]$ are nested and their lengths tend to zero. Their common point is $8\eta$. [Forward construction and uniqueness](mathlib/CollatzNearestShadow.lean) · [Strict bounds](mathlib/CollatzNearestEquivalence.lean)

For a finite example take $\eta=76/81$. Its first three real values are $76/81,19/18,19/16$. The first two errors, $-5/81$ and $1/18$, give labels `10`; taking floors after multiplying by 8 gives the successive states $7,8,9$. At the third value the error is $3/16>1/9$. The aligned path stops there because $9$ admits neither next label.

For the **isolated-ones restriction**, there is an exact additional test: two consecutive rounding errors may never both be negative. The possible errors also lie in narrower intervals: $[0,1/17]$ for label 0 and $[-1/9,-1/17]$ for label 1. The interval bounds are necessary conditions. To see where 17 comes from, write $d_i=8x_i-w_i$. Two steps give $81d_i=9e_i+8e_{i+1}+64d_{i+2}$. Isolated ones give $9e_i+8e_{i+1}\le9$, hence $\sup_i d_i\le9/(81-64)=9/17$. The signed error satisfies $9u_i=d_{i+1}-e_i$. [Exact sign test](mathlib/CollatzNearestEquivalence.lean) · [Restricted interval bounds](mathlib/CollatzNearestShadow.lean)

There is also a version using only integers. An infinite aligned path exists exactly when a sequence of integers $k_i$ with $k_0>0$ satisfies $9|8^n k_{i+n}-9^n k_i|\le8^n+9^n$ for every $i,n\ge0$. This version is included in the ordinary dependency-free Lean build. [Integer dictionary](lean/CollatzNearestInteger.lean) · [Integer equivalence](lean/CollatzNearestSigns.lean)

### Forbidding consecutive label-1 pairs

Can a fixed positive seed stay in the aligned family forever if two consecutive labels may never both be 1? Here a label of 1 means a complete pair of gaps $(2,1)$. We ran a local Z3 search for a termination certificate and checked arithmetic consequences in Lean. **Termination under this restriction remains open.**

**An exact residue reformulation.** Let $s_i=w_i+w_{i+1}$. Its label is $f_i=e_i+e_{i+1}$, which lies in $\{0,1\}$ under the restriction. Thus the sums themselves follow the ordinary aligned-pair map. Moreover $8s_i=17w_i+e_i$, so every sum is 0 or 15 modulo 17. The converse holds for a single fixed infinite path: from an ordinary aligned path confined to those two residues, recover $w_i=\lfloor 8s_i/17\rfloor$ and $e_i=(8s_i)\bmod17$. For example, the boundary states $391,440,495,557$ have labels `101`. Their sums $831,935,1052$ have residues $15,0,15$ and labels `11`. A proof that every positive aligned path eventually exits the family or leaves the two residues would settle the restricted question. [Finite and infinite equivalences](lean/CollatzPairNo11.lean)

**A bound for every position on a hypothetical infinite path.** For a signed polynomial $P=\sum p_jX^j$, let $M(P)$ be the largest sum of coefficients taken from nonadjacent indices (the empty selection is allowed). At any time $t$, the digit sum $\sum p_je_{t+j}$ is at most $M(P)$. If $P(9/8)>0$, Lean proves $\sum p_jw_{t+j}\ge 8-M(P)$ at every cut. For the three comparisons in the 281-pair proof, the digit bounds improve from 7 each to 6, 4 and 6. A finite version gives an odd starting seed of at least **6,715,137,257,265** for 281 pairs with this restriction. This strengthens the previous Lean comparison certificate. The exhaustive 40-pair minimum above already gives a larger numerical exclusion. [Ordering theorem](lean/CollatzPairNo11Order.lean) · [Finite seed certificate](lean/CollatzPairNo11Certificate.lean)

**What the solver tested.** In the coordinate $u=w-3$, the two moves are $8q+4\to9q+5$ (label 1) and $8q+5\to9q+6$ (label 0). The mixed-base encoding has 72 octal/nonary digit swaps, nine leading-digit conversions, and three end-marker transitions remembering the previous label. The swaps and conversions preserve the represented integer. We sought natural affine matrix interpretations weakly decreasing on every rule and strictly decreasing on at least one end-marker transition. An infinite admissible path must use all three transitions infinitely often: a tail avoiding one is eventually all zeros or alternating. An all-zero run consumes three factors of 2 from $w$ per pair. An alternating `01` block consumes six from $17w+8$.

Z3 4.15.4 returned `unsat` in **both** reading directions for (dimension, maximum matrix or offset entry) equal to $(1,4),(2,1),(2,2),(3,1)$. The bit-vector widths cover every intermediate product and sum. The alternating identity and a contracting radix-7 rewrite system served as positive controls. These are solver results for the encoded templates; larger matrices and other orderings remain possibilities. Reproduce with `python3 experiments/CollatzPairMatrixSearch.py --suite`. [Search program](experiments/CollatzPairMatrixSearch.py) · [Yolcu, Aaronson and Heule, §§2–4](https://arxiv.org/pdf/2105.14697#page=7)

**Why the alternating divisibility proof stalls.** For every $k\ge2$, a genuine positive finite path realizes `1`, then $k$ zeros, then `1`, then $k$ more zeros, then `1`. Immediately after each of the first two ones, the state is $8^k$ times an odd number. Any score that is constant across those odd multiples for sufficiently large $k$ returns to its original value across a whole block. The block uses all three legal phase transitions. Lean proves that this defeats *any* natural-number score using the previous label, a fixed number of low bits, and the exponents of 2 in any fixed finite list of integer polynomials evaluated at the state. It cannot decrease on one of the three transitions and stay nonincreasing on the others. [Lean obstruction](lean/CollatzPairNo11Rank.lean)

<details>
<summary>An arithmetic extension to finitely many primes (outside Lean)</summary>

Fix finitely many moduli and finitely many observations of the form $v_p(P(w))$, where $P$ is a fixed integer polynomial and $v_p$ counts factors of the prime $p$. Ignore identically zero polynomials, whose observations are constant. Include the prime factors of all the moduli. We can make all the observations agree at both ends of a genuine positive run containing each legal phase transition.

Take a large prime $s$ and the label block consisting of a 1 followed by $s-1$ zeros. Its endpoint is $(9^s w+9^{s-1})/8^s$. Its rational fixed point is $c=-9^{s-1}/D$, where $D=9^s-8^s$. Choose $s$ larger than all the tracked primes. Then $D$ is coprime to each: this is immediate for 2 and 3, and for $p>3$ the order of $9/8$ modulo $p$ is between 2 and $p-1$, so it cannot divide $s$. The fixed points are distinct as $s$ varies, so we can also ensure that none of the chosen polynomials vanishes at $c$.

Choose a common modulus $M$ divisible by the tracked moduli and by $p^{1+v_p(P(c))}$ for each observation. Since $D$ is invertible modulo $8^sM$, take a positive integer $w\ge3$ congruent to $c$ modulo $8^sM$. The identity $9c+1=-8^s/D$ ensures that the desired label block is legal. Its endpoint $w'$ satisfies $w'-c=(9/8)^s(w-c)$, so both ends agree with $c$ modulo $M$. Consequently every observation agrees at the two ends, including the previous-label phase when the block starts after a zero. The argument limits ranks based on these observations. A score reading the whole ordered string can distinguish the two ends.

</details>

#### Can a local rule turn every surviving path into a smaller one?

Suppose a Boolean rule reads the current pair label, the previous $a$ labels and the next $m$ labels. It emits one new label per pair and may use any truth table. Can its output on **every** finite path with isolated ones be realized by a positive aligned path starting lower? **For every choice of $a,m$ there is one finite input that defeats all rules of those widths.** The seed and the input length are chosen before the rule. The output may use consecutive ones, and its first $a$ labels can be chosen freely. A smaller initial odd Collatz value is equivalent to a smaller boundary state $w$, since the odd value is $2w-5$. [Lean theorem `no_two_sided_descent`](lean/CollatzPairRecodingPast.lean)

For a small example, take $w_0=1927$. The next five labels are `10101`, and the boundary states are $1927,2168,2439,2744,3087,3473$. A rule reading two labels sees only `10` and `01`, in alternation. Here are all its possible four-label outputs. Iterating $8v_{i+1}=9v_i+f_i$ determines one initial residue modulo $8^4=4096$ in each case.

| Output word | Least possible positive boundary state |
| --- | ---: |
| `0000` | 4,096 |
| `0101` | 2,168 |
| `1010` | 1,927 |
| `1111` | 4,095 |

Some much smaller seeds last four pairs: $56$ emits `0110`. The two-label rule cannot emit that word on this input, since it must give the same answer both times it sees `10`.

The construction for arbitrary $m$ uses one isolated `1`. Starting at $7\cdot8^L$ gives $L$ zeros and takes the state to $7\cdot9^L$. The next state is $(7\cdot9^{L+1}+1)/8$. Powers of 9 run through all residues congruent to 1 modulo 8 at each higher power of 2. Choosing $L$ appropriately therefore makes this next state divisible by as large a power of 8 as needed, supplying a long suffix of zeros. With forward lookahead alone, the rule has a constant answer $b$ outside the $m+1$ windows that see the pulse. [Seed construction](lean/CollatzPairIsolatedPulse.lean)

For the proof with $a=0$, the zero prefix forces $v_0+b=h8^{L-m}$ for a positive integer $h$. Write $Q=7\cdot8^m$, so $w_0=Q8^{L-m}$. If $v_0<w_0$, then $h\le Q$. Across the pulse the discrepancy $Q(v+b)-hw$ starts at zero. After the pulse the long constant suffix makes the discrepancy divisible by a power of 8 larger than its possible magnitude. It must again be zero. If $a_0,\ldots,a_m$ are the output bits around the pulse, the resulting equality is

$$h8^m=Q\sum_{j=0}^m 9^{m-j}8^j(a_j-b).$$

The left side is positive, which rules out $b=1$. At least one $a_j$ must then be 1, and every weight is at least $8^m$. Hence $h\ge Q$. With $b=0$ this gives $v_0\ge w_0$, contradicting strict descent. The argument concerns recoding all finite paths at the same clock. A method that selects a variable-length return time or uses a property of an infinite survivor has a different hypothesis. [Weighted identity](lean/CollatzPairRecodingBridge.lean) · [End-to-end obstruction](lean/CollatzPairLocalDescent.lean)

Allowing $a$ past labels gives the output up to $a$ extra positions to respond *after* the pulse. The backwards calculation is where the ternary history matters. Write $U$ and $G$ for the cleared-denominator weights of the $a$ startup bits and the $a$ delayed response bits. Strict descent would force $9^a v_0+U=7\cdot8^{L+1}G$. Modulo 9 the multiplier is either 2 or 7. At the final position neither can turn a binary 1 into a binary digit, so both last digits must be 0. Cancel a factor of 9 and repeat. This removes all $a$ positions and leaves $v_0=0$, contradicting a physical output. [Lean proof with arbitrary startup bits](lean/CollatzPairRecodingPast.lean)

The same witness works even if the rule can inspect fixed numbers of low **binary and ternary digits of the current state**. The preceding $a$ labels and the next $m$ labels already determine $w_i$ modulo $9^a8^m$. This includes $2a$ low ternary digits and $3m$ low binary digits. Increasing $a$ and $m$ covers any prescribed finite counts. For example, at $a=m=1$ the preceding and current labels determine the state modulo 72. This identifies exactly which part of the original Boolean-machine intuition the obstruction tests. [Lean theorem `no_mixed_residue_descent`](lean/CollatzPairRecodingPast.lean)

<details>
<summary>Why adding two adjacent states produces the modulo-17 transformation</summary>

There is also a classification for forward-looking rules ($a=0$) with a weaker size requirement. Suppose a fixed rule $F$ of lookahead $m$ admits an output on every finite input with isolated ones, with $3\le v_0\le Cw_0$ for some fixed $C$. Then on valid windows it copies one input label or adds two adjacent input labels, possibly shifted. If output ones must also be isolated, only copying remains. The passage from the size hypothesis to this classification is a paper argument. Lean checks the arithmetic uniqueness and the shape of the impulse response. [Finite moment lemmas](lean/CollatzPairLocalRecoding.lean)

To see this, take any nonempty finite arrangement $A$ of isolated ones with zero padding on both sides, and write $t=8/9$. After the first $L$ zeros we can prescribe **any** suffix beginning with 1 while keeping the starting seed $7\cdot8^L$. A suffix of length $N$ has one required starting residue modulo $8^N$. That residue is 7 modulo 8. As $L$ varies, $7\cdot9^L$ visits every such residue. [Unique starting residue](lean/CollatzPairWindows.lean) · [Power-of-9 lifting](lean/CollatzPairIsolatedPulse.lean)

Let $b=F(0,\ldots,0)$, index the finite input $A$ on the integers, and evaluate $F(A)$ with zero input elsewhere. The pulse calculation above gives

$$\frac{\sum_i t^i(F(A)_i-b)}{\sum_i t^i A_i}=\frac{h}{7\cdot8^m}.$$

Indeed $v_0+b=h8^{L-m}$ and $1\le h\le C\cdot7\cdot8^m+1$. Lengthening the trailing zeros makes the endpoint discrepancy vanish since its size across the fixed pattern is bounded uniformly over this finite set of $h$. This also gives $b=0$, since all these ratios are positive. Any two patterns placed sufficiently far apart have disjoint response windows. The ratio for their union is the weighted average of their two ratios, with the second weight proportional to $t^d$ at separation $d$. Distinct ratios would give infinitely many different averages, contradicting the finite set of values of $h$. Thus there is one ratio for every pattern.

For a single 1, let $S\subseteq\{0,\ldots,m\}$ be the offsets where it produces a 1 in the preceding windows, including its own position. For two input ones separated by $d\ge2$, the common ratio makes the weighted output equal the sum of the two individual responses. Finite words with coefficients in $\{0,1,2\}$ are determined by their weight: after denominators are cleared, reducing modulo 8 gives the first coefficient, and cancellation gives the next. Thus two offsets in $S$ cannot differ by $d\ge2$, since superposing the responses at that separation would produce a 2. The nonempty $S$ is a singleton or two consecutive offsets. The same uniqueness applied to any finite input now proves the claimed rule. Both possibilities are realized by shifted states $w_j$ or adjacent sums $w_j+w_{j+1}$. The latter is exactly the modulo-17 construction above.

</details>

**A comparison with rational-base numeration.** Equal length-$k$ label blocks starting at $i<j$ imply $8^k\mid w_j-w_i$. Growth then gives $8^{k+j}<(w_0+1)9^j$. For an infinite aligned path this implies at least $17.65k-O_{w_0}(1)$ distinct length-$k$ blocks. This asymptotic bound is the base-$9/8$ case of Dubickas's Theorem 3. The finite Lean result also excludes a specific form of recursive construction: if a prefix of $6L$ labels is tiled from the start by two words of lengths at most $L$, one of length $L$, then $(8^6/9^5)^L<w_0+1$. In this statement the tile covering the end of the prefix may extend beyond it. A fixed positive seed therefore cannot sustain such tilings with arbitrarily large $L$. [Finite factor and tiling proofs](lean/CollatzPairFactorSeparation.lean) · [Dubickas's bound, restated in equation (1.3) by Andrieu, Eliahou and Vivion](https://arxiv.org/html/2510.11723#S1)

A specific automatic label word passes this repeat inequality at every length. Its even positions carry the Thue–Morse digits and its odd positions mark the multiples of 257 in a second sequence. Its 2-adic generating function rules out an integer seed. Lean verifies the repeat inequality and a second proof of exclusion that cancels the periodic sequence by subtraction. [Word, proofs, and scope](notes/cycle-languages-and-rotations.md#an-automatic-word-that-passes-the-repeat-test-at-every-length)

Each fixed depth of the aligned-pair machine has a survival test using addition alone, but no single Presburger formula can test survival with both the seed and depth as inputs. For the full shortcut map, Altman's integer-complexity theorem implies that an escaping orbit would spend a fraction tending to zero below each fixed defect bound. [Proofs and references from Lagarias's Vienna survey](notes/integer-complexity-and-orbits.md)

Kolmogorov complexity gives a finite first-descent estimate for seeds with incompressible binary digits. For the aligned-pair machine, most long label words require large seeds, but the *least* seed surviving a given number of pairs always has a fixed-size program when that number is supplied. [Program length, parity, and the smallest surviving seed](notes/program-length-and-collatz.md)

### What a sublinear recurrence bound would prove

Let $L(n)$ denote the **least** order of a homogeneous rational recurrence valid on the first $n$ terms of $b$. Coefficients can vary with $n$. For each seed of either map [Lean proves the equivalence](lean/CollatzOrderDichotomy.lean)

$$
 L(n)=o(n)
 \quad\Longleftrightarrow\quad 2L(n)\le n\ \text{eventually}
 \quad\Longleftrightarrow\quad L(n)\ \text{is bounded}
 \quad\Longleftrightarrow\quad \exists i<j,\ y_i=y_j.
$$

The [Berlekamp–Massey jump rule](https://crypto.stanford.edu/~mironov/cs359/massey.pdf#page=3) gives $L(n)+L(n+1)=n+1$ whenever the order increases. Thus an eventual half-length bound freezes the order. The earlier endpoint estimate then bounds the orbit, forcing a repeat. Conversely, a repeat gives $z_i b_{k+j}=z_j b_{k+i}$ for every $k\ge0$. This rules out divergence if proved for every input, while permitting cycles other than $1,2$.

**A single prefix can suffice for ordinary Collatz.** For $x<2^w$, [Lean proves](lean/CollatzOrderBounds.lean) that an order-$r$ recurrence matching $n$ terms predicts the entire sequence with its original coefficients whenever

$$
 n\ge\max\{(r+1)^2,\ 16r+3+w\}.
$$

The extra coordinate $z$ obeys $z_{i+1}=6z_i-4b_i$. The Boolean condition $b_i(b_i-z_i)=0$ is linear in the pairwise products of the $r+1$ register coordinates. The quadratic length guarantees that this constraint continues forever. The second threshold uses the finite seed to recover every later bit of the actual orbit.

For $n\ge2(515+w)$ every ordinary Collatz seed satisfies $L(n)\le n+1-\sqrt n$. A nonrepeating orbit also satisfies $L(n)>\sqrt n-1$. The upper bound remains linear. For either map, on a nonrepeating orbit, $\liminf L(n)/n=0$ is equivalent to $\limsup L(n)/n=1$. Sublinear order on a subsequence with bounded ratios of successive lengths would already force a repeat.

**Exact checks.** If the orbit first enters $\{1,2\}$ at time $t$, [Lean proves](lean/CollatzRepeatOrder.lean) $L(n)=t+2$ for every $n\ge2t+3$. For [seed 27](lean/CollatzOrderExamples.lean) this gives 71 from length 141 on $T$ and 49 from length 97 on $G$. Run [the exact rational checks](experiments/CollatzOrderChecks.py) with `python3 -B experiments/CollatzOrderChecks.py`. The script also builds a family of finite words that delay the first failure of the Boolean test for quadratically many clocks in the register size. The seed changes with the word. See pages 8–10 of the [note](output/pdf/zero-tail-growth.pdf) for the proofs and the distinction between finite examples and a fixed input.

### Minimum seeds and ternary histories

For either surviving map $F$, let $m_F(t)$ be the least integer $x>1$ with $F^j(x)\ge x$ through shortcut clock $t$. [Lean proves](lean/CollatzMinimumSeed.lean) that escaping every fixed seed cap is equivalent to convergence of every positive input. **The unrestricted bound remains open.** The following results use individual finite segments, with no random trajectory assumption.

**A longer correspondence.** A gap counts shortcut clocks from one odd input to the next. Pair odd inputs by $\phi(x)=3x-2$. As long as the gaps are 1 and 2, the two paths keep that pairing at odd inputs. The minimum-seed bounds for this short-gap subsystem are equivalent, including all ternary residue classes on the $G$ side. A way to include starts outside the image of the pairing is $G(2x-3)=\phi(x)$ for odd $x>1$. In [the exact transfer](lean/CollatzShortConjugacy.lean), survival from $2x-3$ for $t+1$ short clocks means that $T$ from $x$ avoids the long-gap row for $t$ input clocks and $3T^i(x)\ge2x-1$ for $0\le i\le t$.

At the first long gap, the paired paths have opposite parity after three clocks. Some return to the pairing. For every $k\ge0$, the following gap blocks have the same total duration $3k+5$.

$$
 T:\ (4,\underbrace{3,\ldots,3}_{k},1)
 \qquad\longleftrightarrow\qquad
 G:\ (3,\underbrace{3,\ldots,3}_{k},2).
$$

Inside this block the corresponding odd values satisfy $Y=6x-1$. At its end they satisfy $Y=3x-2$ again. The two machines can have different minima inside a block.

**Ternary information on a single path.** Write $y_i$ for the odd states, $a_i$ for the gaps, $S_i=\sum_{j<i}a_j$ and $M_i=3^i/2^{S_i}$. Each step satisfies $2^{a_i}y_{i+1}=3y_i+c_i$, with $c_i=5$ for $G$ at gap 1 and $c_i=1$ otherwise. The last $k$ gaps determine the endpoint modulo $3^k$. For short $T$ gaps, [the converse holds](lean/CollatzTernaryHistory.lean). The last trit gives the last gap, then division by 3 reveals the preceding state one trit less precisely. At paired endpoints one extra trit on $G$ conveys exactly the same information.

For a segment of distinct odd states, let $N(H)$ count visits below $H$. A visit below $3^k$ is determined by its $k$-gap history, apart from the first $k$ indices. Counting possible histories bounds the logarithm of the support, also called order-zero Rényi entropy. In the paired family the two states of the gap automaton have transition counts $((2,1),(1,1))$. Squaring this matrix sends $(8,5)$ to $(55,34)\le7(8,5)$, including room to count partial blocks. For arbitrary gaps, [a second proof](lean/CollatzGapOccupancy.lean) weights binary parities by 3 and 2. Each visit below $2^w$ either completes $k$ gaps quickly, maps to a smaller visit below $6\cdot3^k$, or lies in the last $k$ positions. Recursing on the smaller visits gives the third row.

| Allowed gaps | Lean bound $N(B^m)\le 2A^m$ | Critical exponent $\log_A B$ |
| --- | --- | ---: |
| Any two fixed positive gap sizes | $A=2,\ B=3$ | 1.58496 |
| Short gaps and the paired blocks above, including partial blocks | $A=7,\ B=9$ | 1.12915 |
| All positive gaps on either machine | $A=2^{491},\ B=2^{512}$ | 1.04277 |

**The growing lower bound.** Suppose all odd states are distinct and stay at least as high as $x=y_0$. Select any $r$ different indices with $M_i\le U$. [The finite inequality](lean/CollatzSeedBound.lean) gives, for $2A^m<r$,

$$
 B^m \le 2U\max\{x,B^L+1\}, \qquad L=10,\ 22,\ 24
$$

respectively. Indeed, one selected state must reach $B^m$. The [reciprocal-sum proof](lean/CollatzGapCorrection.lean) controls the accumulated additive error at every index. High states cost a convergent geometric series. At low states the factors are at most $(y_i+2)/y_i$ and telescope when the distinct odd inputs are sorted. The constants are conservative, especially $B^L=2^{12288}$ for arbitrary gaps.

It follows that **the minimum seed over such segments tends to infinity with $r$** if $U=K r^\beta$ for fixed $K$ and nonnegative rational $\beta<\log_A B$. The Lean version clears denominators by raising to an integer power. The selected indices can be arbitrarily far apart. In particular, if the unrestricted bound fails, [remaining_cases](lean/CollatzMinimumSeed.lean) produces a no-drop path above 1 that either repeats or, for every $\beta<512/491$ as above and every fixed $K$, eventually has fewer than $r$ indices anywhere with $M_i\le K r^\beta$.

**A linear bound that permits repeats.** If $1\le M_i\le2$ for **every** prefix through $n\ge26{,}244$ complete gaps, then [Lean proves](lean/CollatzBalancedGaps.lean) $n<108x$ on either machine. No distinctness or initial height assumption is needed. The normalized height $y_i/M_i$ increases by $c_i/(3M_i)$ per gap, giving $x+i/6\le y_i\le 2x+10i/3$. The band forces all gaps to be 1 or 2. For $k=3^m$, $m\ge6$, and $n\ge36k$, suppose $x\le k$. The first $k+1$ odd states are below $6k$ and the last reaches at least $6k$. A repeat in the initial part would trap the orbit there. Distinctness would put $k+1$ visits below $3^{m+2}$, where the ternary bound allows at most $2\cdot 2^{m+2}\le k$. Thus $x>k$. Choosing the largest such $k$ gives the result for every $n$ in range.

This band selects exactly one gap word at each length, with $S_i=\lfloor\log_2(3^i)\rfloor$. Every finite word of that form occurs. With $C_0=0$ and $C_{i+1}=3C_i+2^{S_i}$, solve $3^n x+C_n\equiv2^{S_n}\pmod{2^{S_n+1}}$ for the least positive $T$ seed. The congruence makes the endpoint odd. Working back through the powers of two forces all the specified gaps. Pairing by $3x-2$ gives a $G$ realization. At $n=26{,}244$ the exact check found a 41,595-bit least $T$ seed. This construction and the next counting comparison are arguments outside Lean.

**A widening band, also allowing repeats.** [The widening theorem](lean/CollatzBalancedGaps.lean) allows arbitrary positive gaps. For every $U=16^m$ with $m\ge9$ it gives

$$
 n\ge9U^{26},\qquad 1\le M_i\le U\quad(0\le i\le n)
 \quad\Longrightarrow\quad x>U^{24}.
$$

Indeed, $x+i/(3U)\le y_i\le U(x+5i/3)$. If $x\le U^{24}$, the first $U^{24}+1$ odd states are below $3U^{25}$ and the final one reaches that height. Thus the initial states are all distinct. The unrestricted visit estimate with $w=100m+2$ and $k=63m-1$ allows at most $U^{24}$ distinct visits below $2^w=4U^{25}$, a contradiction. This gives a growing seed bound even for many different gap words at each length. The starting scale $U=16^9$ makes the theorem asymptotic in practice.

**Why counting alone leaves a gap.** Consider $2h$ short gaps with exactly $h$ of each kind and at least as many ones as twos in every prefix. There are $\binom{2h}{h}/(h+1)$ such words, giving one bit per gap in the limit. Every prefix has $S_i\le3i/2$ and hence $M_i\ge(3/\sqrt8)^i$. Among any $r$ distinct indices one is at least $r-1$. Thus $r$ is bounded whenever all selected multipliers are at most $K r^\beta$, for any fixed $K,\beta$. Every finite word here is realizable by the parity bijection, including a final odd bit. Each has arbitrarily high lifts with distinct odd states since the affine functions for different indices have different slopes. These words have the full exponential rate of the binary gap language and are distinguishable in ternary. Whether a **fixed small positive integer** can continue indefinitely remains the missing arithmetic question.

Long blocks introduce an additional obstruction. Put $x=49{,}617{,}665{,}019+2^{36}h$. [A simultaneous merger](lean/CollatzPairedCollision.lean) sends $x,x+4$ to the same $T$ endpoint after 35 shortcuts and sends $\phi(x),\phi(x+4)$ to the same $G$ endpoint. All four paths stay strictly above their starts through the merger. The larger member of either pair can never be the minimum survivor at any horizon. The same exclusion holds for the larger of the two $G$ predecessors $2x-3,2x+5$.

Run [the exact checks](experiments/CollatzMinimumSeed.py) with `python3 experiments/CollatzMinimumSeed.py`. The table uses **complete odd gaps**, which differ from the shortcut horizon in $m_F(t)$. Rank is the largest $r$ for which at least $r$ of the multipliers $M_1,\ldots,M_n$ are at most $r^{26/25}$. It can fall when the minimizing seed changes.

| Gaps $n$ | Least $T$ seed | Rank | Least $G$ seed | Rank |
| ---: | ---: | ---: | ---: | ---: |
| 50 | 703 | 46 | 3,915 | 49 |
| 100 | 270,271 | 16 | 36,219 | 17 |
| 140 | 1,126,015 | 28 | 1,703,675 | 96 |

### Independence for nearby machines

These constructions use a Rosser sentence $R$ for Peano arithmetic (PA). A code $p$ is bad when it proves $R$ and no $q\le p$ proves its negation. Each test is finite. Under consistency, there are no bad codes, yet PA can neither prove nor refute the universal claim. The [research note](output/pdf/pa-machines.pdf) explains how to make termination equivalent to that claim.

| Construction | What it preserves | What changes |
| --- | --- | --- |
| [One-unit changes](lean/CollatzUnitGuard.lean) | Every even step, the $1,2$ cycle and the ordinary map on a density-one set | Some odd steps use $(3n-1)/2$. The next-bit parity split fails at 5 and 7. |
| [Parity refinement](lean/CollatzDyadicGuard.lean) | Every even step, every parity split, and the original map on 13 of 16 classes under consistency | Three classes change in the terminating baseline. An activated check would create an explicit nontrivial cycle. |
| [Fixed affine table](lean/CollatzSparseMachine.lean) | Every even step, the $1,2$ cycle and agreement outside a set of residue classes of arbitrarily small positive density | Each desired tolerance uses its own finite table. The exceptional classes can simulate a register program. |

The one-unit program looks ahead twice the input bit length $\ell(n)$. With no bad codes it reaches 1 in at most $2n\ell(n)$ steps. For $w\ge2$, verifying the codes through $3w$ suffices for all positive inputs below $2^w$. Termination of the single input $2^w-1$ rules out bad codes through $w$. The same independence argument applies to the universal 7/13 return even with the deadline $26n\ell(n)+2$.

Two limits explain why the examples differ. Agreement on a density-one set forces exact equality for any fixed finite affine table, and for any map whose low output bits are locally determined by finitely many low input bits. Also, an output change of at most one cannot preserve all the first parity splits with the same output parities at 0 and 1.

**Verification boundary.** [Lean](lean/CollatzIndependence.lean) checks the dynamics, counts, rigidity statements and the reduction from a register program satisfying an explicit restart specification. The [Rosser argument](lean/CollatzRosser.lean) works with abstract sentence codes, a proof checker, arithmetic rules and a diagonal fixed point. The PA instantiation, internal PA proofs of the reductions, and compilation of the proof checker into a concrete register program are paper arguments. The original two-branch Collatz conjecture remains open. The results do not establish its independence.

### What a finite input forces

Let $s_t(y)$ count the odd inputs in the first $t$ shortcut steps from $y$, and let $M_t(y)=3^{s_t(y)}/2^t$. [CollatzZeroTail.lean](lean/CollatzZeroTail.lean) proves the following statements for an individual orbit from $x$ with no repeated state.

* $M_t(x)$ tends to infinity. This holds even along arbitrarily sparse subsequences of times.
* For **each** $w\ge485$ with $2x<2^w$, the orbit visits a $w$-bit integer $y$ such that, with $m=\lceil w/5\rceil$ and $C_m=27^m+29^m$,

$$M_t(y)>1+\frac{1}{9C_m}\qquad\text{for every }t>0.$$

  The same $y$ works for all $t$. Every later value exceeds $y+y/(9C_m)$. Since $3^{41}<2^{65}$, every such prefix also satisfies $65s_t(y)>41t$. The witness may change with the bit length. The cutoff 485 is a sufficient width for the estimates, with no limit on the time to reach that width or to find a return.

**How the proof uses finite inputs.** Once a value fits in $5m$ bits, all higher input bits are zero. The [width bound](lean/CollatzWidthGrowth.lean) then allows at most $C_m$ visits below $32^m$ on a nonrepeating orbit. Advancing each visit by $5m$ clocks gives distinct outputs from the same finite set. Summing the resulting bounds over successive size ranges controls the accumulated contribution of the odd-step $+1$. On any nonrepeating segment whose inputs stay above or at $32^{96}$, the actual growth factor is at most $9/8$ times the parity multiplier, for any segment length.

Consider a band $[W/2,W)$ with $32^{97}\le W\le32^m$ and $2x<W$. At its last upward crossing of $W/2$ the orbit lands at or below $3W/4$. If each visited point in the band admitted a positive time with $M_t\le1+1/(9C_m)$, concatenate $C_m$ such segments. Their combined multiplier stays at most $9/8$. Including the additive correction, each endpoint is at most $(3W/4)(9/8)^2<W$. This gives $C_m+1$ distinct visits below $32^m$, a contradiction. Intermediate values may leave the band.

**What remains open.** Lean proves that every positive orbit eventually repeats if and only if there are arbitrarily large $W$ for which some $m$ with $W\le32^m$ gives a successful relaxed test for **every** integer in $[W/2,W)$. Each integer may take its own time. Establishing those bands remains open. Any positive cycle passes the relaxed test over a full lap, so one must also prove that every positive cycle contains 1 to obtain the universal 7/13 conclusion.

**A check on the binary argument.** [CollatzTailControl.lean](lean/CollatzTailControl.lean) proves the same affine lifting rule for the shortcut maps with odd branch $(3n+c)/2$ for odd $c$. With $c=5$, the finite seed $19$ follows $19\to31\to49\to76\to38\to19$. Its repeating parity block $11100$ never gives a positive prefix at or below $7/13$. The zero tail and the lifting rule alone therefore leave room for failure. This example concerns a different map.

### The 7/13 return test

Put $r=8k+5$. Starting at the crest $3^r-1$, the first three shortcut inputs are even, odd, even. The next state is

$$X(k)=(3^{8k+6}-1)/8.$$

Write $b_j$ for the number of odd inputs in the first $j$ shortcuts from $X(k)$ and $w$ for its bit length. The question is whether some $1\le j\le w$ has $13b_j\le7j$. Equality counts as a return. Write $\tau(k)$ for the first such positive time without the width restriction, or infinity if none exists.

**Why this matters for descent.** The [tilted record theorem](lean/CollatzTiltedRecord.lean) applies to every $r\ge13$. If the crest stays at least $2^r-1$ for $5r$ steps, take the last minimum $t$ of $13s_t-7t$ in that window, with $s_t$ counting odd inputs from the crest. The state there is the odd integer

$$x=2\left\lfloor\frac{4\cdot3^m+2^t}{8\cdot2^t}\right\rfloor+1,\qquad m=r+s_t.$$

The [carry proof](lean/CollatzTiltedCarry.lean) bounds the ordinary normalized error by $7463/6005<5/4$. Comparing the record with the first even step bounds the contribution of the initial minus one by $1/2$. These estimates force the displayed rounding. The [width proof](lean/CollatzTiltedWidth.lean) gives $t<4r$ and $r\le\operatorname{bits}(x)\le5r-t$. Every positive prefix up to that width must have odd fraction strictly greater than $7/13$. When $t=3$ in our progression, $x=X(k)$. A return excludes this choice of record. Later records still need separate control.

**A uniform bound on exceptions.** In any $8192^n$ consecutive parameters starting at $a\ge2n$, at most $7883^n$ miss the width deadline. For arbitrary $a$ the allowance increases by at most $2n$. These [Lean bounds](lean/CollatzTiltedDensity.lean) imply density zero for misses, uniformly in the interval start, by covering arbitrary intervals with blocks of the next larger size.

The key identity is that changing $k$ to $k+2^t$ changes $X$ by an odd multiple of $2^{t+2}$. The two trajectories have the same first $t+2$ decisions and opposite next decisions. The first two decisions are always odd. Weighting each odd step by seven and each even step by six gives total weight $49\cdot13^t$ at time $t+2$ across any $2^t$ consecutive parameters. For $t=13n$, a miss with $k\ge2n$ must have at least $7n+2$ odds by that time. Each costs at least $49(7^7 6^6)^n$, and $13^{13}/(7^7 6^6)<7883$.

**An infinite family with a pointwise guarantee.** For every $k\ge2$ having at most two ones in its lowest 2,290 binary positions, [Lean proves](lean/CollatzTiltedSparse.lean) $\tau(k)\le\min(w,2292)$. All higher bits are free. The [kernel-checked certificate](lean/CollatzTiltedChecks.lean) uses the fact that a return at $j$ survives every change to the parameter above its lowest $j-2$ bits. Since $\tau(0)=91$, only 89 choices for the first set bit can change this return. For each choice the next search stops at its own return time minus two. This leaves 4,892 pairs to check. Small parameters have their own deadline check.

**What the finite calculations establish.** The [Python certificate](experiments/CollatzTiltedSparse.py) extends the argument to at most three ones in the low 3,729 bits, or at most three zeros in the low 3,349 bits. The respective return bounds are 3,731 and 3,351. Only $k=0,1$ miss the deadline in the first family and none do in the second. The three-bit certificates use exact Python arithmetic and are separate from the Lean proof. An independent [scan](experiments/CollatzTiltedFamily.py) of $0\le k<2^{20}$ found just two misses. At $r=5$ the width is 7 and the first return is 91. At $r=13$ the width is 20 and the first return is 23. Both misses are also proved in Lean.

**The remaining gap.** The same pairing [forces a delay](lean/CollatzTiltedDelay.lean) in every block of $2^t$ parameters. Some member begins with $t+2$ consecutive odd steps, hence cannot return before $\lceil13(t+2)/7\rceil$. No fixed lookahead suffices. The density estimate still permits infinitely many exceptions. A proof for the entire progression would have to control the continuation once all free binary digits of the individual parameter have been consumed.

### Can the adaptive search terminate?

Call a $t$-bit prefix $a$ **live** when $\tau(a)>t+2$. The search adds a new highest set bit $i$ to $k$ if $k<2^i$ and $k$ is live at depth $i$. [Lean proves](lean/CollatzAdaptiveBranch.lean) that the visited parameters in $[2^t,2^{t+1})$ are exactly $2^t+a$ for live $a<2^t$. Every positive parameter missing the width deadline must be visited.

The unrestricted search has an infinite branch beginning $0,1,5,21,149,32917,\ldots$. At each node let $h=v_2(X(k)+1)$ and set bit $h-2$. The initial odd run grows by at least one. Each step changes the integer, so this leaves open whether every sufficiently large fixed $k$ returns by its own width.

**Exact streaming tests.** [Lean proves](lean/CollatzAdaptiveMemory.lean) that any two distinct live $t$-bit prefixes give different answers on some common extension of at most $3t+20$ bits. A deterministic machine reading from low to high and reporting survival at each depth needs at least $2^{6n}$ states at depth $13n$. The [research note](output/pdf/adaptive-rule.pdf) gives a sharper counting argument and a separate application of the Subspace Theorem to recurrences for the weighted parity digits. Those two arguments have not been formalized. The machine bound concerns exact answers at every depth. An argument specific to the final zero continuation of an integer could avoid this requirement.

### Why the unrestricted truncation bound would prove Collatz

Write $Z(m,u)=2\lfloor 3^m/2^{u+1}\rfloor+1$ and let $b_j$ count the odd inputs in the first $j$ shortcut steps from $Z(m,u)$. Section 2 of the [balanced-record note](output/pdf/balanced-record.pdf) proposes an eventual bound on the maximum score over all cuts and admissible lengths. Consider just this fragment.

> For every fixed integer $A$ there is a threshold $M(A)$ such that for every $m\ge M(A)$ and $u\ge1$ with $Z(m,u)\le A$, if $2b_i>i$ for every $1\le i\le5m$, then $28b_{5m}-15(5m)\le2m+15$.

This statement is [equivalent to Collatz](lean/CollatzPowerPrefixes.lean). Every positive integer occurs as a leading binary block of arbitrarily late powers of three. The integer proof finds two powers whose normalized leading digits are close enough that repeatedly multiplying by their normalized ratio cannot skip the desired interval. Appending one bit therefore produces any fixed odd $z\ge3$ as a cut infinitely often.

If $z$ were the least positive counterexample, it would be odd and all its iterates would be at least $z$. Each odd step at $x\ge3$ multiplies by at most $(10/3)/2$, so $2^j\le(10/3)^{b_j}$. Since $(10/3)^4<2^7$, every positive prefix satisfies $4j<7b_j$. Its score exceeds $j$, hence at $j=5m$ it beats $2m+15$ whenever $m>5$. Taking $A=z$ contradicts the fragment. Conversely, if every seed converges, the finitely many seeds up to $A$ reach the $1,2$ cycle in uniformly bounded time. Their scores then decrease by two every two steps. This reverse implication uses the fixed cap.

**How long can the gaps be?** Lean also proves that arbitrarily long consecutive runs of $P(m)\le5m$ would imply Collatz. Here $P$ is the note's maximum score. Even testing just the endpoint suffices. For a prescribed prefix $a$, choose $q=3^b/2^d$ with $1<q<(a+1)/a$ and fix $K$ with $q^K>4a$. For any starting exponent $N$, divide $3^N$ by a power of two to put it in $[1/4,1/2)$. Multiplying by $q$ repeatedly must enter $[a,a+1)$ within $K$ steps. The prefix therefore occurs between $N$ and $N+bK$. A least counterexample would force $P(m)>5m$ with bounded gaps, but the bound depends on that unknown seed. The observed run from 438 through 4095 cannot settle the question.

**A smaller sufficient test for Mersenne descent.** Suppose the orbit from $3^r-1$ stays above or at $2^r-1$ throughout the $5r$ window and the odd-count budget fails. At the last minimum of the parity balance we must have $Z\ge2^r-1$ and $3\nmid Z$. Let $u$ be the elapsed time, $d\ge1$ the deficit of odd steps relative to even steps, and $m=r+(u-d)/2$. Then $2^{r-1+u}\le3^m$. Using $3^{41}<2^{65}$ gives

$$17m+41(d-1)<41r.$$

Thus a candidate must retain at least $r>17m/41$ binary digits. A fixed seed can no longer recur at arbitrarily large $m$ under these constraints. [The conditional theorem](lean/CollatzReachableCut.lean) keeps the exact remaining length $L=5r-u$ and threshold $2m+15d$. Proving the score bound on this smaller domain remains open.

## Mathematica notebooks

Open the `.nb` files in Mathematica. They are working notebooks with saved inputs, outputs, and exploratory notes. [CollatzConsise.nb](notebooks/CollatzConsise.nb) is a starting point for the Boolean generator. [CollatzJacobsthalNumbers.nb](notebooks/CollatzJacobsthalNumbers.nb) develops the bucket-index calculations. The two MUnit notebooks load `CollatzBinary/CollatzBinary.m` from a separate checkout.

| Notebook | Contents |
| --- | --- |
| [InfiniteBooleanMachines.nb](notebooks/InfiniteBooleanMachines.nb) | Asks how to reason about iteration of the add-one, left-shift, conditional-shift and Collatz circuits at arbitrary width. [Boolean proofs and examples](notes/boolean-machines.md) |
| [BoolProb.nb](notebooks/BoolProb.nb) | Explores Boolean normal forms, expression size, and probability estimates for high-bit predicates. The product rule used in the estimates assumes independence. |
| [BooleanAdder.nb](notebooks/BooleanAdder.nb) | Prototypes Boolean full-adder formulas and vector addition with explicit carries. Some examples call an external `symbolic2Matrix` helper. |
| [BooleanLogicAndCollatz.nb](notebooks/BooleanLogicAndCollatz.nb) | Journal-article scaffold with a project abstract on width-by-width Boolean Collatz formulas and placeholder sections on Collatz and circuits. |
| [ColatzTes.nb](notebooks/ColatzTes.nb) | MUnit tests comparing the seven-bit Boolean transition with numerical Collatz evaluation. |
| [ColatzTest.nb](notebooks/ColatzTest.nb) | MUnit tests for the Boolean generator at five, nine, and twelve bits. A saved five-bit comparison differs at input 25. |
| [Collatz.nb](notebooks/Collatz.nb) | Generates numerical trajectories and minimizes truth tables to obtain bit-transition formulas for small widths. |
| [CollatzConsise.nb](notebooks/CollatzConsise.nb) | Builds and iterates the Boolean Collatz generator. Includes formula-construction tools, high-bit experiments, and cycle questions. |
| [CollatzCycles.nb](notebooks/CollatzCycles.nb) | Iterates Boolean formulas at fixed widths and inspects the resulting expressions and cross terms in a cycle investigation. |
| [CollatzData.nb](notebooks/CollatzData.nb) | Collects sample trajectories and counts or groups their lengths and binary-digit behavior. |
| [CollatzEntryCounters.nb](notebooks/CollatzEntryCounters.nb) | Builds Boolean cycle-entry expressions at 3–5 bits and exact ordinary-step truth tables through 16 bits. Shows why seed 39 separates two output gates, how 65,536 low-bit endings reduce to 19,275 distinct continuation rules, and why equal rules stay equal under every common extension. An eight-step reduction for adjacent seeds certifies when a child can reuse its parent's count. |
| [CollatzFinal.nb](notebooks/CollatzFinal.nb) | Develops symbolic rules for the highest three output bits and checks their width-by-width recurrence. |
| [CollatzJacobsthalNumbers-scratch.nb](notebooks/CollatzJacobsthalNumbers-scratch.nb) | Scratch calculations for classifying bucket transitions and indexing their inverse or related sequences. |
| [CollatzJacobsthalNumbers.nb](notebooks/CollatzJacobsthalNumbers.nb) | Defines bit-width buckets and their transition indices. Studies the three cases, their Jacobsthal boundary formulas, and example bucket graphs. |
| [CollatzCircuitStatistics.wls](experiments/CollatzCircuitStatistics.wls) | Compares literal counts and input-bit influence for the two shortcut signs. [Results and derivation](notes/circuit-statistics.md) explain the Jacobsthal counts for flipping the units bit. The [literature review](notes/statistical-literature.md) compares bit frequencies, reflected inputs and descent after the first block of ticks. |
| [CollatzLogic.nb](notebooks/CollatzLogic.nb) | Tabulates Boolean transition formulas for successive input and output widths up to eleven and twelve bits. |
| [CollatzLogicGenerator.nb](notebooks/CollatzLogicGenerator.nb) | Implements a recursive generator for low and high output-bit formulas across input widths. |
| [CollatzPatterns.nb](notebooks/CollatzPatterns.nb) | Looks for recurring high-bit terms and for the way new variables enter Boolean formulas when the width increases. |
| [CollatzProofs.nb](notebooks/CollatzProofs.nb) | Works through finite-width transition arguments for two to five input bits and follows cases that reach larger widths. |
| [CollatzSynchronousRankings.nb](notebooks/CollatzSynchronousRankings.nb) | Interactive companion to the [finite-state ranking paper](output/pdf/synchronous-rankings.pdf). Trace a carry, compare ranks, measure waits, repeat a reader loop, follow shared parities, splice orbit segments and compare low and high alignment. |
| [Fermat.nb](notebooks/Fermat.nb) | Standalone symbolic scratch notebook expanding binary-digit expressions for sums of squares and higher powers. |
| [ProofOfCollatz.nb](notebooks/ProofOfCollatz.nb) | Develops candidate inductive formulas for the high output bits and examines Boolean exclusions and cross terms. |
| [ProvingCollatzRecurrence.nb](notebooks/ProvingCollatzRecurrence.nb) | Models Collatz transitions with a vector full adder and a right shift to compare numerical and symbolic recurrence formulas. |
| [ProvingCollatzRecurrence2.nb](notebooks/ProvingCollatzRecurrence2.nb) | Continues the full-adder and shift approach with alternate carry and Boolean normalization formulas. |
| [bcolatzScratch.nb](notebooks/bcolatzScratch.nb) | Scratch implementation of a Collatz bit generator with large-width and formula-size experiments and an incomplete base-three follow-on. |
| [collatz3Proof.nb](notebooks/collatz3Proof.nb) | Tests symbolic Boolean substitutions and minimization in a small-width Collatz derivation. |
| [proof1forcollatz.nb](notebooks/proof1forcollatz.nb) | Gives an elementary argument that the binary representation of $3n+1$ for positive odd $n$ contains at least two zero bits. |
| [scratchBoolean.nb](notebooks/scratchBoolean.nb) | Empty Mathematica scratch notebook. |
| [volumecurves.nb](notebooks/volumecurves.nb) | Standalone notebook defining and plotting normalized Monday and Tuesday volume curves. |

### What the entry counters tell us about convergence

The notebook groups binary endings by their endpoint after a fixed number of shortcuts and the number of odd steps taken. Wirsching counted these paths backwards from a prescribed endpoint in 2003. The closest match is Fourier Wren's October 2026 rStation manuscript. It defines the same number of distinct pairs at each width, gives the same binomial upper bound with an optimized exponent, and reports 3,213,595 distinct pairs at 24 bits. The notebook provides an executable construction of the circuits and an independent check through 16 bits. [Wirsching, §1](https://www.math.uni-bielefeld.de/baake/algdyn/posden.pdf#page=3) · [Fourier Wren, final paragraphs before the references](https://rstation.ai/problems/collatz/papers/64/v1#:~:text=The%20exact%20values%20of)

The fraction $95/126$ measures the coverage of the notebook's explicit rule for reusing a parent's count. A 2026 preprint by Said Duran gives a stronger asymptotic result. For a set of adjacent starting pairs of natural density one, the paths meet after the same number of shortcuts with equal odd-step counts, hence at the same ordinary clock time. This applies to even/next-odd pairs as well. For each fixed meeting deadline, all sufficiently large seeds stay above the trivial cycle up to that deadline. Thus for a density-one set of parents the odd child has the same entry count as its even sibling whenever either count is finite. Whether their common path reaches the cycle is a further question. [Said Duran, Corollary C](https://doi.org/10.5281/zenodo.23003524) · [Petojević and Tamura, §§11–12](https://arxiv.org/html/2611.39424v1#S11)

The $3n-1$ map gives an exact check on what counting can establish. Run the two shortcut maps from complementary positive residues $r$ and $2^k-r$, with $0<r<2^k$. After $j$ steps their sum is $2^{k-j}3^{p_j}$, where $p_j$ is their common odd-step count. Until $j=k$ the sum is even, so the parities agree at the next decision. A pair of even steps halves the sum, and a pair of odd steps multiplies it by $3/2$ because the constants cancel. At width $k$ the rule $(p,b)$ for $3n+1$ therefore corresponds to $(p,3^p-b)$ for $3n-1$. The zero residue contributes a separate singleton on both sides. Every width has identical class sizes, yet the positive $3n-1$ orbit $5\to7\to10\to5$ avoids 1. Further progress toward convergence would require information about which smaller positive orbit a particular seed can reach or join. [Reflection of the two maps, Corollary 11.13](https://arxiv.org/html/2611.39424v1#S11)

### Fast representatives of the 20 exceptional parity words

Claude's optimal eight-bit local ranking table can fail to decrease on 20 of 512 nine-step parity words. Each of the twenty classes contains a positive fraction of seeds that reach 1 within $10.46\ln n$ ordinary steps in every sufficiently large interval $[2^w,2^{w+1})$. The bound holds simultaneously in every refinement fixing up to $\eta w$ low bits, for some $\eta>0$. The proof combines recent inverse-tree and equal-time merger estimates. Prescribing even shortcuts after one of the twenty words lets us go deeper. With only $\lceil\log_2 w\rceil$ bits free, a positive fraction of that refinement reach 1 in $w+O(\log w)$ ordinary steps. The note includes a worked merger starting from 511, the earlier result on hitting times in residue classes, and an exact finite census. [Proof and counts](notes/fast-entry-residue-classes.md) · [Reproducible checker](claude/lenses/inverse_rank8.py)

### Which leading bits occur in the inverse tree of 1?

**[A one-hit test for convergence](notes/one-hit-blocks.md)**. The follow-up argument gives a positive fraction of completely fast blocks of length $2^{\lfloor\sqrt n\rfloor}$. A single counterexample would force a positive fraction of completely nonconverging blocks at the same widths. Thus it would suffice to find one converging seed per block in all but a vanishing fraction along a sequence of widths. The [early merger estimate](notes/early-block-mergers.md) also gives runs of length at least $X^\gamma$ for some $\gamma>0$, where $X=2^n$. These are written arguments for review. Lean checks the deterministic comparisons and an [example with 16 consecutive seeds](notes/one-hit-blocks.md#2-a-block-that-survives-adding-every-high-part). The one-hit premise and Collatz remain open.

For $X=2^n$, a [rotation argument](notes/inverse-rotation.md) gives a uniform positive fraction of fast seeds in every interval of length at least $X/n^{0.12}$ inside $[X,2X)$ for all sufficiently large $n$. The [short-block analysis](notes/inverse-blocks.md) shows how the first odd member represents a block of $2^{\lfloor\sqrt n\rfloor}$ consecutive seeds. A positive fraction of these aligned blocks in each long interval are nearly full of seeds reaching 1 by ordinary step $8n$. Proving that almost every block is well covered remains open. The note includes a counterexample to inferring this from the estimates alone. Lean checks the finite implications. The asymptotic arguments are written proofs for review. [Rebuild and reproduce both experiments](notes/inverse-blocks.md#6-reproduction-and-scope)

### What happens to one orbit in 511 modulo 512?

The seed 37,375 visits this class twice. At the two visits it still needs 261 and 229 ordinary steps to reach 1, missing the logarithmic deadline both times. If a fast representative may lie anywhere, forcing every orbit from this class to reach one is equivalent to Collatz. Lean checks an explicit inverse construction even for seeds whose odd run ends after exactly nine shortcuts. It also checks a finite countdown on repetitions of nine odd shortcuts and one halving, and a descent test when the run lengths change. The note explains why, under Mazur's fixed-target density theorem, any counterexample would give a positive lower density of nonconverging representatives in the exact-nine class. [Re-entry proofs and density criterion](notes/reentry-at-511.md)

### Can the exact-nine class reach 100% along selected cutoffs?

The convergence fraction in $511\bmod1024$ has the same limit as the full population, using the cited density results. Its value is open. Lean proves the class subsequence criterion is equivalent to Collatz, using Mazur’s rebuilt fixed-target theorem. The density-one premise remains open. In each large binary interval, a positive fraction of the class belongs to growing blocks of consecutive representatives that merge together and reach 1 within $11\ln n$ ordinary steps. Four explicit neighbors all first reach 1 in 148 ordinary steps. The note gives the block count and the covering estimate that would be needed for 100%. [Proofs, example, and sources](notes/density-of-the-exact-nine-class.md)

Both Mazur density proofs were rebuilt from their pinned sources. Lean verified the precise hypotheses used here and the axioms for all seven published declarations. [Audit, reproduction commands, and Lean bridge](paper/mazur-audit/README.md)

A second comparison sends almost every representative to a smaller seed with a long suffix of binary ones, using the rebuilt synchronization upper bound. Lean checks three families explaining why a second fixed companion cannot improve the exponent in the merger failure bound. [Smaller seeds and the two-companion obstruction](notes/density-of-the-exact-nine-class.md#comparing-with-a-smaller-seed)

Allowing $1+\lfloor\log_2 H\rfloor$ smaller companions improves the order of the fraction missing all comparisons by shortcut $H$. In each of the three rows the paper argument gives $o(H^{-1/2})$, using the single-shift synchronization theorem and Tao's renewal estimate. It gives no guarantee for an individual seed on successive attempts. Lean checks the finite comparison rule and a concrete success with the sixth companion. [Growing-family proof and experiment](notes/growing-companion-mergers.md) · [Synchronization audit](paper/synchronization-audit/README.md)

The seed 3,583 reaches 1 yet permanently misses every smaller companion in the prescribed family. For two convergent paths, twice the odd count minus the elapsed time at a visit to 1 decides whether they ever have a balanced meeting. Two further certified misses differ by exactly 1,024, ruling out a stronger single congruence common to all misses in this family. [Proof, example and restrictions on a least counterexample](notes/permanent-companion-misses.md)

One explicit binary suffix in each row forces a balanced meeting with a smaller candidate. A globally least Collatz counterexample would also have a bound on the terminal ternary 2s after each doubling, and in every prefix of $5k$ shortcuts it must visit $3\bmod4$ more than $k$ times. [Congruence and parity exclusions](notes/permanent-companion-misses.md#forbidden-terminal-ternary-digits-for-a-least-counterexample)

## Lean modules

| File | Contents |
| --- | --- |
| [BooleanStreams.lean](lean/BooleanStreams.lean) | Defines wires, clocks and escape. Proves that for an orbit of finite words, escape is equivalent to absence of repetition. |
| [BooleanIncrement.lean](lean/BooleanIncrement.lean) | Proves the carry formula, the two-tick rule and escape by wire induction. |
| [BooleanShifts.lean](lean/BooleanShifts.lean) | Proves the moving-wire law for left shift and classifies all cycles of the parity-controlled shift. |
| [BooleanCollatz.lean](lean/BooleanCollatz.lean) | Equates the three nested full adders and branch gates to a three-state carry circuit. Proves preservation of finite live inputs. |
| [BooleanParity.lean](lean/BooleanParity.lean) | Inverts finite and infinite parity traces, classifies two-tick returns and proves both truth values recur for live finite inputs. |
| [BooleanSmall.lean](lean/BooleanSmall.lean) | Checks the eight-wire base case by Boolean lists and unrestricted-width feedback in the Lean kernel. |
| [BooleanTraceMemory.lean](lean/BooleanTraceMemory.lean) | Proves that the exact synchronous parity encoder must distinguish every length of an initial run of true wires. |
| [BooleanBlocks.lean](lean/BooleanBlocks.lean) | Propagates four-wire constraints, proves a width-dependent deadline for five-tick alarms and characterizes convergence using alternate observations of two low wires. |
| [BooleanRegeneration.lean](lean/BooleanRegeneration.lean) | Proves period doubling, realizes every finite word beyond exhaustion and gives opposite event runs with the same stored state. |
| [BooleanExhaustion.lean](lean/BooleanExhaustion.lean) | Splits the wires into state and unread part, characterizes the values held when a finite input runs out, and proves that every positive integer prime to three occurs after exhaustion. |
| [BooleanExtensions.lean](lean/BooleanExtensions.lean) | Proves that inserting alternating pairs preserves cycle entry and contrasts this with the residual growth from solid true runs. |
| [CollatzCycleWords.lean](lean/CollatzCycleWords.lean) | Proves that the affine endpoint equation forces the prescribed parities and gives an exact nontrivial-cycle test. |
| [CollatzCycleSpacing.lean](lean/CollatzCycleSpacing.lean) | Proves the two-sided divisor and spacing bounds for arbitrary integer orbit windows, and checks the numerical inequalities for the 886-step example. |
| [CollatzCycleSplit.lean](lean/CollatzCycleSplit.lean) | Factors the complete denominator for matched half lengths and odd counts and realizes all four factor outcomes. |
| [CollatzCycleComparators.lean](lean/CollatzCycleComparators.lean) | Compares two arbitrary symbol strings through divisibility and proves the unique jointly accepted seed is 1. |
| [CollatzCycleSyndromes.lean](lean/CollatzCycleSyndromes.lean) | Constructs a local inverse that lets the two factor tests read independently prescribed streams of residues modulo three. |
| [CollatzCycleModuli.lean](lean/CollatzCycleModuli.lean) | Uses chosen moduli to test the two input bit counts independently and bounds the required slot size. |
| [CollatzCycleHull.lean](lean/CollatzCycleHull.lean) | Bounds closed orbits of contracting blocks and recognizes nontrivial cycles using finite partial maps. |
| [CollatzDescent.lean](lean/CollatzDescent.lean) | Defines the shortcut map, parity counts, and affine lifting. Proves the parity-word bijection and gives reusable descent certificates. |
| [CollatzMersenneReentry.lean](lean/CollatzMersenneReentry.lean) | Constructs exact-nine ancestors of every target prime to three, concatenates genuine excursions, and proves the equivalence between eventual entry into a fast set and Collatz. |
| [CollatzNineOddCircuit.lean](lean/CollatzNineOddCircuit.lean) | Gives the exact number of consecutive nine-odd, one-even blocks a particular positive seed can follow. |
| [CollatzReentryCofactor.lean](lean/CollatzReentryCofactor.lean) | Proves an exact cofactor descent test and bounds how many consecutive variable-length runs can satisfy its length criterion. |
| [CollatzReentryWitness.lean](lean/CollatzReentryWitness.lean) | Checks the complete list of visits to 511 modulo 512 from 37,375 and their ordinary hitting times. |
| [CollatzReentryDensity.lean](lean/CollatzReentryDensity.lean) | Counts preimages, transfers positive lower density of failures to the exact-nine class, and derives the subsequence equivalence from an explicit fixed-target density hypothesis. |
| [CollatzDensityWindows.lean](lean/CollatzDensityWindows.lean) | Bounds the number of blocks disrupted by failed mergers and checks the one-per-block and bounded-binary-suffix covering inequalities. |
| [CollatzBlockMix.lean](lean/CollatzBlockMix.lean) | Relates the total number of misses to the number of poorly covered blocks and counts of disagreements at short shifts. |
| [CollatzSuffixBridge.lean](lean/CollatzSuffixBridge.lean) | Compares two low-bit patterns on the same high part through a chain of balanced meetings, accounting for the difference in odd counts. |
| [CollatzInverseClock.lean](lean/CollatzInverseClock.lean) | Transfers visits to 1 across balanced meetings and proves the exact saving in ordinary steps for a successful rotation. |
| [CollatzClockStrip.lean](lean/CollatzClockStrip.lean) | Shows how crossing of odd-step counts constrains an entire family when contacts with either extreme lead to mergers. |
| [CollatzBlockAnchors.lean](lean/CollatzBlockAnchors.lean) | Lifts synchronized blocks to arbitrary high bits, transfers visits, counts whole aligned blocks and proves that the predecessor sets of 5 and 85 are disjoint. |
| [CollatzDensityDiscrepancy.lean](lean/CollatzDensityDiscrepancy.lean) | Compares a residue-class count with the global count at the same cutoff by counting adjacent label changes. |
| [CollatzDensityQuartet.lean](lean/CollatzDensityQuartet.lean) | Checks the 148-step first arrival of four consecutive class members and proves their synchronized merger persists under every common higher-bit extension. |
| [CollatzDensityGuards.lean](lean/CollatzDensityGuards.lean) | Checks three residue families in which two smaller-seed comparisons reduce to a single comparison at distance one. |
| [CollatzGrowingCompanions.lean](lean/CollatzGrowingCompanions.lean) | Constructs a comparison seed matching any prescribed number of low bits, bounds the remaining displacement, and checks a merger of 314,879 with the smaller seed 109,567. |
| [CollatzMergerSignature.lean](lean/CollatzMergerSignature.lean) | Classifies balanced meetings for convergent pairs, certifies three permanent misses, and proves necessary congruences for a globally least counterexample. |
| [CollatzCompanionExclusions.lean](lean/CollatzCompanionExclusions.lean) | Checks three binary suffixes forcing smaller-companion mergers and the ternary divisibility restriction on a globally least counterexample. |
| [CollatzVisitBudget.lean](lean/CollatzVisitBudget.lean) | Proves descent with at most 11 simultaneous low-bit events per 43 ticks over a prefix, and equivalence of the unrestricted test to Collatz. |
| [CollatzParityExclusion.lean](lean/CollatzParityExclusion.lean) | Bounds the endpoint of an orbit avoiding 1 and relates its odd count to the number of visits to 3 modulo 4. |
| [CollatzGrayGaps.lean](lean/CollatzGrayGaps.lean) | Reads the next odd gap from trailing Gray ones, checks the three-bit aligned-pair residues, and proves how the Gray word extends at $4x+1$. |
| [CollatzBlockHandoffBudget.lean](lean/CollatzBlockHandoffBudget.lean) | Proves the two-block odd-count test for every seed above one and the exact first descent of $39+256q$. |
| [CollatzBlockHandoff.lean](lean/CollatzBlockHandoff.lean) | Decides the earliest possible endpoint descent among extensions and gives arbitrarily high starts attaining the sharp first-drop time after an all-odd prefix. |
| [CollatzBlockHandoffOffset.lean](lean/CollatzBlockHandoffOffset.lean) | Bounds a parity word's additive term and translates a factor-two slope bound into a strict drop at the specified endpoint. |
| [CollatzRunDescent.lean](lean/CollatzRunDescent.lean) | Evaluates all-odd runs from $2^rq-1$ and subsequent halving runs. Tracks odd counts and proves bucket-drop bounds. |
| [CollatzBucketBounds.lean](lean/CollatzBucketBounds.lean) | Relates convergence to per-width descent bounds. Checks small buckets and constructs delayed first drops. |
| [CollatzCoalescence.lean](lean/CollatzCoalescence.lean) | Gives exact mergers for neighboring or related inputs and transfers convergence through a common future. |
| [CollatzCoefficient.lean](lean/CollatzCoefficient.lean) | Gives the affine carry formula, bounds runs of expanding parity blocks, and compares inverse costs after a common future. |
| [CollatzSecondBlock.lean](lean/CollatzSecondBlock.lean) | Proves the shifted carry identity, its error and floor bounds at a record low of the multiplier, and the odd-step surplus forced by an interval without a new record. |
| [CollatzBalancedRecord.lean](lean/CollatzBalancedRecord.lean) | Bounds the shifted carry by less than two units at a minimum of the parity balance, recovers the exact odd state, and gives a conditional descent test for the full $5r$ window. |
| [CollatzCutObstruction.lean](lean/CollatzCutObstruction.lean) | Proves the odd-step surplus for any seed at least three that never descends and the two directions of the bounded-cut test given prefix occurrence. |
| [CollatzUniversalReturn.lean](lean/CollatzUniversalReturn.lean) | Proves the equivalence of the unrestricted 7/13 return test and convergence, and gives a counterexample to the bit-length deadline in each width. |
| [CollatzZeroTail.lean](lean/CollatzZeroTail.lean) | Bounds the additive correction on high, nonrepeating orbits. Proves a multiplier obstruction in every sufficiently large bit length and an equivalent test for eventual periodicity on arbitrarily large bands. |
| [CollatzTailControl.lean](lean/CollatzTailControl.lean) | Proves affine lifting with a variable additive constant and exhibits a finite-input 7/13 failure for the shortcut $3n+5$ map. |
| [CollatzRosser.lean](lean/CollatzRosser.lean) | Derives both Rosser unprovability conclusions and transfers them along internally proved equivalences in an abstract proof system. |
| [CollatzUnitGuard.lean](lean/CollatzUnitGuard.lean) | Proves the one-unit rule, time and width bounds, an increasing odd orbit for a bad code, and rigidity under the first parity split. |
| [CollatzDyadicGuard.lean](lean/CollatzDyadicGuard.lean) | Constructs cycle traps preserving binary refinement. Proves halting equivalences for a terminating baseline and the exact Collatz baseline. |
| [CollatzRegisterTable.lean](lean/CollatzRegisterTable.lean) | Verifies a finite affine representation of register instructions and checks register updates using coprime factors. |
| [CollatzSparseMachine.lean](lean/CollatzSparseMachine.lean) | Embeds a source map in sparse exceptional classes. Proves entry from every positive start, simulation, repetition transfer and finite table preservation. |
| [CollatzIndependence.lean](lean/CollatzIndependence.lean) | Proves density zero, the bounded and unbounded 7/13 equivalences, and two rigidity results. Combines the Rosser and register constructions with explicit hypotheses. |
| [CollatzTwoUnit.lean](lean/CollatzTwoUnit.lean) | Derives periodicity of bounded changes from binary refinement, proves a sharp density lower bound and classifies the five rules within two units. Proves that no injective relabeling embeds the ordinary map in the surviving alternative. |
| [CollatzShortConjugacy.lean](lean/CollatzShortConjugacy.lean) | Transfers short-gap minimum bounds and verifies a family of returns through long gaps. |
| [CollatzPairedCollision.lean](lean/CollatzPairedCollision.lean) | Certifies simultaneous 35-clock mergers and excludes the larger starts at every horizon. |
| [CollatzTernaryHistory.lean](lean/CollatzTernaryHistory.lean) | Recovers ternary digits from gap histories and proves exact decoding for short Collatz gaps. |
| [CollatzHankelBox.lean](lean/CollatzHankelBox.lean) | Finds a small nonzero integer relation on a rectangular array and propagates it along a rational recurrence. |
| [CollatzHankelGrowth.lean](lean/CollatzHankelGrowth.lean) | Turns the dyadic divisibility of the scaled orbit into an endpoint bound and a linear lower bound on recurrence order. |
| [CollatzOrderJump.lean](lean/CollatzOrderJump.lean) | Proves the rational Berlekamp–Massey jump rule, extension with fixed coefficients and the consequences of an eventual half-length bound. |
| [CollatzRepeatOrder.lean](lean/CollatzRepeatOrder.lean) | Converts an orbit repeat to a recurrence and proves the exact eventual order for trajectories entering the usual cycle. |
| [CollatzOrderDichotomy.lean](lean/CollatzOrderDichotomy.lean) | Equates sublinear order with orbit repetition and characterizes low-order subsequences through later jumps. |
| [CollatzSpanBound.lean](lean/CollatzSpanBound.lean) | Proves a dimension bound by integer elimination for vectors separated by linear forms. |
| [CollatzQuadratic.lean](lean/CollatzQuadratic.lean) | Proves that a homogeneous Boolean identity on two coordinates of a linear system propagates after a quadratic number of tests. |
| [CollatzLinearContinuation.lean](lean/CollatzLinearContinuation.lean) | Extends a finite recurrence to an infinite sequence obeying the two allowed ordinary Collatz corrections. |
| [CollatzBitRealize.lean](lean/CollatzBitRealize.lean) | Removes a fixed multiplier from dyadic tests and proves the tests uniquely select the ordinary Collatz trajectory. |
| [CollatzIntegerRigidity.lean](lean/CollatzIntegerRigidity.lean) | Identifies a legal recurrent continuation with the actual integer orbit via a small polynomial relation. |
| [CollatzOrderBounds.lean](lean/CollatzOrderBounds.lean) | Certifies repetition from a single prefix, bounds both ends of the order range and proves a half-order point exists in each doubling interval. |
| [CollatzOrderExamples.lean](lean/CollatzOrderExamples.lean) | Checks first entry and derives the exact eventual order for seed 27 under both rules. |
| [CollatzRankExample.lean](lean/CollatzRankExample.lean) | Proves an exponential lower envelope and high recurrence order for finite Mersenne prefixes. |
| [CollatzSparseEvens.lean](lean/CollatzSparseEvens.lean) | Expands the shifted orbit into a positive sum. Deduces superlogarithmic growth of the even count from an explicit Diophantine hypothesis. |
| [CollatzBalancedPairs.lean](lean/CollatzBalancedPairs.lean) | Realizes a two-digit base-9/8 rule on both maps and proves uniqueness of sums of up to seven terms on an infinite path. |
| [CollatzPairDigits.lean](lean/CollatzPairDigits.lean) | Tests the next pair in ternary and the previous pair in binary. Verifies the update on appending a digit group. |
| [CollatzPairWindows.lean](lean/CollatzPairWindows.lean) | Classifies every mixed past and future window, proves conservation of its quotient and shows that the two extensions commute. |
| [CollatzPairScale.lean](lean/CollatzPairScale.lean) | Compares two rounding orbits at scale seven and proves that $w$ and $7w$ both survive $k$ pairs exactly when $8^k$ divides $w$. |
| [CollatzPairBitPlanes.lean](lean/CollatzPairBitPlanes.lean) | Decomposes every residue into three weighted aligned-pair residues and proves uniqueness and consistency at shorter widths. |
| [CollatzPairColumnBalance.lean](lean/CollatzPairColumnBalance.lean) | Proves the constant-column divisibility test for any list of windows and verifies the three-window and weighted seed bounds. |
| [CollatzPairCarry.lean](lean/CollatzPairCarry.lean) | Computes the same signed carry from either end of a Boolean word and identifies the two rounding remainders with actual digits. |
| [CollatzPairPascal.lean](lean/CollatzPairPascal.lean) | Characterizes fixed positive seeds by five eventual Pascal identities and proves a wider region of agreement on a physical path. |
| [CollatzPairGap.lean](lean/CollatzPairGap.lean) | Transports signed comparisons along a path and proves an integer lower bound for every polynomial positive at 9/8. |
| [CollatzPairCertificate.lean](lean/CollatzPairCertificate.lean) | Combines three power-sum comparisons into a kernel-checked seed bound for 281 aligned pairs. |
| [CollatzPairOrder.lean](lean/CollatzPairOrder.lean) | Bounds rational recurrence order of the raw pair bits using divisibility at both ends of a window. |
| [CollatzPairTests.lean](lean/CollatzPairTests.lean) | Forces a Pascal defect, bounds the complexity of a band of agreement and checks the 40-pair witness. |
| [CollatzPairNo11.lean](lean/CollatzPairNo11.lean) | Decodes zero runs between isolated ones and proves the equivalence with two residue classes modulo 17. |
| [CollatzPairNo11Rank.lean](lean/CollatzPairNo11Rank.lean) | Builds positive paths that return to the same exact power-of-two divisibility after a block containing all three phase transitions. |
| [CollatzPairNo11Order.lean](lean/CollatzPairNo11Order.lean) | Uses nonadjacent coefficient sums to strengthen the ordering inequalities at every cut. |
| [CollatzPairNo11Certificate.lean](lean/CollatzPairNo11Certificate.lean) | Checks the stronger finite seed bound for 281 pairs with isolated one labels. |
| [CollatzPairIsolatedPulse.lean](lean/CollatzPairIsolatedPulse.lean) | Constructs positive seeds with one isolated label 1 and arbitrarily long prescribed zero padding. |
| [CollatzPairLocalRecoding.lean](lean/CollatzPairLocalRecoding.lean) | Checks weighted-word uniqueness and the shapes permitted by one- and two-pulse tests. |
| [CollatzPairRecodingBridge.lean](lean/CollatzPairRecodingBridge.lean) | Translates the padding on two integer paths into an exact equation for the labels near the pulse. |
| [CollatzPairLocalDescent.lean](lean/CollatzPairLocalDescent.lean) | Gives one finite input for each lookahead width on which every realizable recoding starts at least as high. |
| [CollatzPairRecodingPast.lean](lean/CollatzPairRecodingPast.lean) | Extends the obstruction to past and future windows, freely chosen startup labels, and fixed low binary and ternary digits of the state. |
| [CollatzNearestInteger.lean](lean/CollatzNearestInteger.lean) | Recovers the integer boundary state and pair label from the rounded coordinate and its sign. |
| [CollatzNearestSigns.lean](lean/CollatzNearestSigns.lean) | Characterizes existence of an infinite aligned path by exact inequalities between pairs of rounded integers. |
| [CollatzNearestShadow.lean](mathlib/CollatzNearestShadow.lean) | Constructs the unique real parameter for a path and bounds the signed errors when ones are isolated. Uses Mathlib. |
| [CollatzNearestEquivalence.lean](mathlib/CollatzNearestEquivalence.lean) | Proves the full real equivalence, the floor decoder, strict endpoint exclusion and the isolated-ones sign test. Uses Mathlib. |
| [CollatzAlternatingCertificate.lean](lean/CollatzAlternatingCertificate.lean) | Checks all eleven natural matrix comparisons and bounds the number of alternating end updates in any derivation. |
| [CollatzPeriodicCenters.lean](lean/CollatzPeriodicCenters.lean) | Constructs phase centers and identifies the common register read by the two sides of each periodic end update. |
| [CollatzPeriodicDigitRules.lean](lean/CollatzPeriodicDigitRules.lean) | Proves the digit swaps, leading conversions, finite register bounds and strict boundary comparisons for any prescribed period. |
| [CollatzAlternatingDescent.lean](lean/CollatzAlternatingDescent.lean) | Constructs arbitrarily large downward jumps of an alternating rank between two increasing inputs in the same residue class. |
| [CollatzAlternatingValuation.lean](lean/CollatzAlternatingValuation.lean) | Computes the exact alternating double-step count and separates the counts of prescribed ternary suffixes. |
| [CollatzAlternatingRank.lean](lean/CollatzAlternatingRank.lean) | Proves that finite natural matrix upper bounds overestimate the count without limit on some short-lived inputs with a fixed suffix. |
| [CollatzPairFactorSeparation.lean](lean/CollatzPairFactorSeparation.lean) | Bounds repeated label blocks and prefixes tiled by two words of unequal or equal lengths. |
| [CollatzInterleavedRepeats.lean](lean/CollatzInterleavedRepeats.lean) | Bounds Thue–Morse matches at every shift and proves the scaled repetitions at positions four and eight times a power of two. |
| [CollatzMarkerSchedule.lean](lean/CollatzMarkerSchedule.lean) | Interleaves Thue–Morse with a marker of period 257 and proves that all repeated blocks pass the aligned-pair seed inequality with a single bound. |
| [CollatzMarkerProjection.lean](lean/CollatzMarkerProjection.lean) | Excludes a Thue–Morse sequence interleaved with any periodic sequence of nonnegative integers in the aligned recurrence from a positive seed. |
| [CollatzGapLanguage.lean](lean/CollatzGapLanguage.lean) | Counts visits on two-gap paths and paths admitted by the paired automaton. |
| [CollatzBalancedGaps.lean](lean/CollatzBalancedGaps.lean) | Proves a linear seed bound in the multiplier band from one to two and a growing bound in widening bands, allowing repeated states. |
| [CollatzGapCorrection.lean](lean/CollatzGapCorrection.lean) | Controls additive corrections using sparse visits and a product over distinct odd values. |
| [CollatzSeedBound.lean](lean/CollatzSeedBound.lean) | Derives a finite seed inequality and uniform growth with the number of moderate multipliers. |
| [CollatzGapWeight.lean](lean/CollatzGapWeight.lean) | Bounds the number of fast gap windows by weighted parity counting. |
| [CollatzGapOccupancy.lean](lean/CollatzGapOccupancy.lean) | Removes restrictions on gap sizes by mapping long windows to smaller states. |
| [CollatzMinimumSeed.lean](lean/CollatzMinimumSeed.lean) | Proves the equivalence with convergence and isolates the cycle and fast-growth cases. |
| [CollatzReturnDensity.lean](lean/CollatzReturnDensity.lean) | Bounds the number of high odd counts at width $13m$ by $7883^m$ out of $8192^m$ residues. |
| [CollatzParityBudget.lean](lean/CollatzParityBudget.lean) | Proves convergence of the one-unit parity-window rule and the equivalence between eventual agreement at every input and Collatz. |
| [CollatzNaturalApprox.lean](lean/CollatzNaturalApprox.lean) | Proves parity refinement, the finite test, the five-cycle family and failure despite arbitrary finite agreement. |
| [CollatzThreeExit.lean](lean/CollatzThreeExit.lean) | Separates exit from multiples of 3 from convergence on the remaining inputs. Proves rigidity under binary refinement. |
| [CollatzBoundedError.lean](lean/CollatzBoundedError.lean) | Proves that sublinear error on a finite table is bounded and limits fixed-time multiplication along all trajectories. |
| [CollatzPowerPrefixes.lean](lean/CollatzPowerPrefixes.lean) | Proves bounded gaps between occurrences of any fixed binary prefix, completes the equivalence, and derives Collatz from arbitrarily long runs of successful endpoint tests. |
| [CollatzReachableCut.lean](lean/CollatzReachableCut.lean) | Narrows the conditional descent test using the original start, the residue modulo three, the deficit, and the resulting exponent bound. |
| [CollatzTiltedCarry.lean](lean/CollatzTiltedCarry.lean) | Bounds the ordinary carry at a minimum of the 7/13 balance using a potential with thirteen initial values. |
| [CollatzTiltedWidth.lean](lean/CollatzTiltedWidth.lean) | Bounds the record time and the binary width using the actual height and the inequality $100\cdot3^{41}\le99\cdot2^{65}$. |
| [CollatzTiltedRecord.lean](lean/CollatzTiltedRecord.lean) | Recovers the rounded odd state and derives the necessary full-width surplus from a failed descent. |
| [CollatzTiltedFamily.lean](lean/CollatzTiltedFamily.lean) | Proves the first three shortcuts, the parameter lift, and arbitrarily long prescribed odd runs even for $r\equiv13\pmod{24}$. |
| [CollatzTiltedDensity.lean](lean/CollatzTiltedDensity.lean) | Computes an exact weighted sum over consecutive parameters and bounds the number of missed deadlines. |
| [CollatzTiltedChecks.lean](lean/CollatzTiltedChecks.lean) | Checks the finite sparse-digit certificate in the Lean kernel. This step took about 94 seconds on the development machine. |
| [CollatzTiltedSparse.lean](lean/CollatzTiltedSparse.lean) | Proves correctness and coverage of the certificate, including the two initial exceptions. |
| [CollatzTiltedDelay.lean](lean/CollatzTiltedDelay.lean) | Forces a delay in every dyadic interval and shows that a failed descent on the certified family requires a record at time seven or later. |
| [CollatzAdaptiveProbe.lean](lean/CollatzAdaptiveProbe.lean) | Recovers the current odd count of a live prefix from its Boolean return answers on finite continuations. |
| [CollatzAdaptiveSeparation.lean](lean/CollatzAdaptiveSeparation.lean) | Calculates the exact power of two in the difference of two diagonal sums of four seeds. |
| [CollatzAdaptiveBranch.lean](lean/CollatzAdaptiveBranch.lean) | Constructs an infinite branch, characterizes the visited nodes, and proves that all positive width misses are visited. |
| [CollatzAdaptiveMemory.lean](lean/CollatzAdaptiveMemory.lean) | Distinguishes every pair of live prefixes by a bounded common extension and exhibits exponentially many necessary states. |
| [CollatzControlInverse.lean](lean/CollatzControlInverse.lean) | Constructs a preimage with $m$ odd ticks in at most $4m$ steps for a positive target prime to three. |
| [CollatzControlOrder.lean](lean/CollatzControlOrder.lean) | Identifies exactly when two powers of three agree on $h\ge3$ low bits. |
| [CollatzPrefixControl.lean](lean/CollatzPrefixControl.lean) | Bounds the length of a low word selecting an affine operation on every possible high word at once. |
| [CollatzControlSymmetry.lean](lean/CollatzControlSymmetry.lean) | Proves that a Boolean function flipping at half its period has no nonidentity affine symmetry with slope a power of three. |
| [CollatzDelayedControl.lean](lean/CollatzDelayedControl.lean) | Encodes, distinguishes and realizes the parity response functions after a fixed extra delay. |
| [CollatzRecodingMath.lean](lean/CollatzRecodingMath.lean) | Proves shared facts about odd slopes and finite injections. |
| [CollatzMultiplierCore.lean](lean/CollatzMultiplierCore.lean) | Defines the normalized shortcut and one-tick conjugacies through a finite width. |
| [CollatzMultiplierWitness.lean](lean/CollatzMultiplierWitness.lean) | Proves the balanced endpoint construction for all odd multipliers at least three. |
| [CollatzMultiplierBound.lean](lean/CollatzMultiplierBound.lean) | Uses two mergers to distinguish exponentially many tables at one cut. |
| [CollatzMultiplierMachine.lean](lean/CollatzMultiplierMachine.lean) | Defines a reversible binary transducer with an explicit finite state budget. |
| [CollatzMultiplierRun.lean](lean/CollatzMultiplierRun.lean) | Proves truncation, composition, inversion and the decomposition at a cut. |
| [CollatzMultiplierScale.lean](lean/CollatzMultiplierScale.lean) | Implements scaling by a ratio of odd signed integers with a bounded carry. |
| [CollatzMultiplierClock.lean](lean/CollatzMultiplierClock.lean) | Checks that scaling preserves each tick for a common multiplier. |
| [CollatzMultiplierExists.lean](lean/CollatzMultiplierExists.lean) | Proves existence and uniqueness by parity orientation at finite precision for normalized rules. |
| [CollatzMultiplierTrie.lean](lean/CollatzMultiplierTrie.lean) | Realizes a finite binary isometry using states indexed by prefixes. |
| [CollatzMultiplierClassification.lean](lean/CollatzMultiplierClassification.lean) | Proves finite-width existence, a quantitative bound for signed constants and both versions of the classification. |
| [CollatzMultiplierAudit.py](experiments/CollatzMultiplierAudit.py) | Builds the general and specialized proofs in a temporary directory and checks their axioms. |
| [CollatzRecodingWitness.lean](lean/CollatzRecodingWitness.lean) | Constructs $2^m$ different endpoints with $m$ odd and $m$ even ticks. |
| [CollatzRecodingLift.lean](lean/CollatzRecodingLift.lean) | Carries a balanced parity prefix through a finite-width translator to $5x+1$. |
| [CollatzRecodingCost.lean](lean/CollatzRecodingCost.lean) | Uses the merger of 1 and 4 to prove the memory lower bound at the cut. |
| [CollatzRecodingExists.lean](lean/CollatzRecodingExists.lean) | Constructs translations of either parity orientation and proves uniqueness at every precision. |
| [CollatzRecodingChecks.py](experiments/CollatzRecodingChecks.py) | Checks six recodings at widths 6, 10, 14 and 18 and reproduces the example. |
| [CollatzDigitEnvelope.lean](lean/CollatzDigitEnvelope.lean) | Proves the sharp bound $T^k(a)+1\leq 3^s$ for $a<2^k$ with $s$ odd steps. Develops quotient bounds and width-extension cutoffs. |
| [CollatzWidthGrowth.lean](lean/CollatzWidthGrowth.lean) | Counts parity weights and bounds the image of the $5m$-bit range. Derives width escape and polynomial-growth repetition bounds. |
| [CollatzOddMersenneBasics.lean](lean/CollatzOddMersenneBasics.lean) | Proves exact early steps for odd-exponent Mersenne starts and a smaller-ancestor construction for exponents congruent to $5$ modulo $6$. |
| [CollatzMersenneGapTwo.lean](lean/CollatzMersenneGapTwo.lean) | Joins an odd Mersenne exponent and its successor two steps after their respective crests, with equal total odd counts. |
| [CollatzMersenneObstacle.lean](lean/CollatzMersenneObstacle.lean) | Proves early extremality for odd-exponent Mersenne starts and lower bounds on odd steps needed by a smaller source to join them. |
| [CollatzMersenneRigidity.lean](lean/CollatzMersenneRigidity.lean) | Separates affine slopes and offsets in bounded post-crest windows. Shows when a collision forces equal suffix clocks and lifts to other exponent classes. |
| [CollatzMersenneClockGap.lean](lean/CollatzMersenneClockGap.lean) | Reduces merger alignment to a finite comparison of powers of two and three. Proves a stronger test for meetings above the original start and verifies the separation factor 75 through clock 64. |
| [CollatzMersenneOddBudget.lean](lean/CollatzMersenneOddBudget.lean) | Bounds growth while inputs stay at or above 63 and proves the 55% descent criterion for Mersenne starts. |
| [CollatzMersenneMerges.lean](lean/CollatzMersenneMerges.lean) | Verifies explicit exponent progressions with exact Mersenne mergers and proves a fixed-gap-two horizon obstruction. |
| [CollatzMersenneAncestors.lean](lean/CollatzMersenneAncestors.lean) | Lifts reverse parity words to obtain smaller ancestors. Certifies ancestor families and excludes smaller ancestors on specified classes. |
| [CollatzMersenneHard.lean](lean/CollatzMersenneHard.lean) | Proves contracting returns and mergers for adjacent pairs and pairs of the form $(x,9x-1)$. Applies them to hard-family crests. |
| [CollatzMersenneHardLift.lean](lean/CollatzMersenneHardLift.lean) | Connects the low bits of the normalized crest to the parameter $M$. Proves bit lifting, periodicity, and negative reference congruences. |
| [CollatzMersenneHardRealization.lean](lean/CollatzMersenneHardRealization.lean) | Constructs whole parameter progressions that realize a prescribed number of hard-family returns followed by a merger. |
| [CollatzMersenneShadow.lean](lean/CollatzMersenneShadow.lean) | Uses the negative fixed point and a negative cycle to separate the pair $(z,9z-1)$ within independent clock bounds. |
| [CollatzMersenneRationalShadow.lean](lean/CollatzMersenneRationalShadow.lean) | Transfers separation of signed rational orbits to positive crests. Proves the bounded-window obstruction for every smaller Mersenne exponent. |
| [CollatzMersenneShadowExitEntry.lean](lean/CollatzMersenneShadowExitEntry.lean) | Evaluates both endpoints and odd counts after a prescribed number of three-step negative-cycle blocks. |
| [CollatzMersenneAfterShadowRigidity.lean](lean/CollatzMersenneAfterShadowRigidity.lean) | Gives a scale condition under which collisions of $(3^dA-1,A-10)$ force equal clocks and the exact difference in odd counts. |
| [CollatzMersenneShadowExit.lean](lean/CollatzMersenneShadowExit.lean) | Realizes a second, exact halving delay in the hard family and verifies the ensuing odd-count deficit and merger obstruction. |
| [CollatzMersenneShells.lean](lean/CollatzMersenneShells.lean) | Gives reusable merger formulas for specific valuations of $r+1$, including odd and even quotient cases. |
| [CollatzMersenneSecondary.lean](lean/CollatzMersenneSecondary.lean) | Develops secondary merger certificates in deep valuation classes, including the class where $r+1$ has valuation 54. |
| [CollatzParityWords.lean](lean/CollatzParityWords.lean) | Verifies explicit parity words for contracting returns, expanding returns, exits, and merger obstructions, including opposite terminal phases. |
| [CollatzRewriteBarrier.lean](lean/CollatzRewriteBarrier.lean) | Proves obstructions with bounded odd-step budgets and checks ascent rewrites that certify smaller sources in specified classes. |
| [CollatzShadowTailTest.lean](lean/CollatzShadowTailTest.lean) | Checks an opposite-phase witness, proves convergence equivalence for one unrestricted tail family, and verifies prefix realization and a ternary constraint for actual parameters. |

### Check the Lean proofs

Use Lean 4.29.0 and its bundled `Std` library. Under elan, the `lean-toolchain` file at the repository root selects that version for a plain `lean` command run inside the repository. From the repository root, compile in dependency order into a temporary directory.

```sh
(
  set -e
  build_dir=$(mktemp -d)
  trap 'rm -rf -- "$build_dir"' EXIT
  export LEAN_PATH="$build_dir"

  for module in \
    BooleanStreams BooleanIncrement BooleanShifts BooleanCollatz BooleanParity \
    BooleanSmall BooleanTraceMemory BooleanBlocks BooleanExtensions BooleanRegeneration \
    SmallMachineSlow SmallMachineInjective SmallMachinePump SmallMachinePumpCases \
    SmallMachineGrowth SmallMachineGrowthCases SmallMachineRegular SmallMachineRegularCases \
    SmallMachinePrefix SmallMachineSweep SmallMachineDivergence SmallMachineRemainder \
    SmallMachineBound SmallMachineCost SmallMachineCostCases SmallMachineCredit \
    SmallMachineCreditCases SmallMachineColumn SmallMachineCycling SmallMachineWindows \
    SmallMachinePermutation SmallMachineWideCycles \
    SmallMachineGrayRule SmallMachineGray SmallMachineFactors SmallMachineFamilies \
    SmallMachineParents SmallMachineCopyRaw SmallMachineToy SmallMachineToyMinimal \
    SmallMachineFive SmallMachineFiveArithmetic SmallMachineSwitch \
    SmallMachineColumns SmallMachineDecision SmallMachineLift SmallMachineLiftWidth \
    SmallMachineCert SmallMachineShort \
    SmallMachineU SmallMachineUCell SmallMachineUFront SmallMachineUSparse \
    SmallMachinePairCarry SmallMachineReturns SmallMachineZero \
    SmallMachineTail SmallMachineFiveSamples SmallMachineApproach SmallMachineWindowOdds \
    SmallMachineLoopCheck SmallMachineLoopData SmallMachineLoopCover \
    SmallMachineLaunch SmallMachineBurst SmallMachineRecursive SmallMachineProgram \
    SmallMachinePlace SmallMachineIsolated \
    SmallMachineAlternating SmallMachineGuard SmallMachineSpacing SmallMachineStream \
    SmallMachineLongOdd SmallMachineAfter SmallMachinePrelude SmallMachineSurplus SmallMachineEndpoints \
    SmallMachineRepay SmallMachineClosed SmallMachineSix SmallMachineReserve \
    SmallMachineMinimize SmallMachineMinimizeEven SmallMachineHome \
    SmallMachinePhase SmallMachineFirst SmallMachineOriginal \
    SmallMachineShared SmallMachineSharedLoop SmallMachineSharedSeries \
    SmallMachineTrap SmallMachineDelayed SmallMachineThin \
    SmallMachineSingle SmallMachineSingleOdd SmallMachineSingleTime \
    SmallMachineSingleStart SmallMachineSingleFamily SmallMachineSingleLift SmallMachineSingleSix \
    SmallMachineReturnDigits SmallMachineReturnFork SmallMachineReturnSieve \
    SmallMachineReturnEven SmallMachineReturnWord SmallMachineReturnExamples \
    SmallMachineTop SmallMachineOddBudget SmallMachinePowerOrder SmallMachineForkOrder \
    SmallMachineBranch SmallMachineClean \
    SmallMachineAffineCycle SmallMachineOrdinaryBound SmallMachineAffineExample SmallMachineInjection \
    SmallMachineDecode SmallMachineHighPhase SmallMachineTwoLoops SmallMachineSplit \
    SmallMachineLoopCode SmallMachineLoopBudget \
    SmallMachineLookahead SmallMachineInverse SmallMachineMerge SmallMachineSilent \
    SmallMachineSilentCharge SmallMachineForkCost SmallMachineSparseFork \
    SmallMachineLaunch133 SmallMachineOverdraft SmallMachineReverse \
    SmallMachineUConvergence SmallMachineUDeadline SmallMachineUMersenne SmallMachineUComparison \
    SmallMachineUImage SmallMachineUImageUpper SmallMachineUImageLower SmallMachineUImageWords \
    CollatzDescent CollatzGrayGaps CollatzRunDescent CollatzBlockHandoff \
    CollatzBlockHandoffBudget CollatzBucketBounds CollatzCoalescence \
    CollatzMersenneReentry CollatzNineOddCircuit CollatzReentryCofactor CollatzReentryWitness \
    CollatzReentryDensity CollatzDensityWindows CollatzDensityDiscrepancy CollatzDensityQuartet CollatzDensityGuards \
    CollatzCoefficient CollatzDigitEnvelope BooleanExhaustion BooleanExhaustionWords CollatzGrowingCompanions CollatzMergerSignature CollatzOddMersenneBasics \
    CollatzControlInverse CollatzControlOrder CollatzPrefixControl CollatzControlSymmetry CollatzDelayedControl \
    CollatzRecodingMath CollatzMultiplierCore CollatzMultiplierWitness CollatzMultiplierBound \
    SmallMachineUTrace SmallMachineUAlarm SmallMachineUEnvelopeLower SmallMachineUEnvelope \
    SmallMachineUEnvelopeRun SmallMachineUPeriodic SmallMachineUFromEnvelope \
    SmallMachineUEnvelopeNFA SmallMachineUCounter SmallMachineUProgress \
    SmallMachineRankCore SmallMachineRankScan SmallMachineRankValues SmallMachineRankLower \
    SmallMachineRankStep SmallMachineRankCompare SmallMachineRankCheck \
    CollatzMultiplierMachine CollatzMultiplierRun CollatzMultiplierScale CollatzMultiplierClock \
    CollatzMultiplierExists CollatzMultiplierTrie CollatzMultiplierClassification \
    CollatzRecodingWitness CollatzRecodingLift CollatzRecodingCost CollatzRecodingExists \
    CollatzCompanionExclusions CollatzParityExclusion \
    CollatzMersenneGapTwo CollatzMersenneObstacle CollatzMersenneRigidity \
    CollatzMersenneClockGap CollatzMersenneOddBudget CollatzVisitBudget CollatzSecondBlock \
    CollatzBalancedRecord CollatzCutObstruction CollatzUniversalReturn CollatzPowerPrefixes \
    SmallMachineRankShadow SmallMachineRankLift SmallMachineRankNear SmallMachineRankDelay \
    SmallMachineRankOnes SmallMachineRankRise SmallMachineRankBarrier SmallMachineRankTrailing \
    SmallMachineRankHigh SmallMachineRankSeparation \
    SmallMachineRankCut SmallMachineRankCutWords SmallMachineRankCutScan \
    SmallMachineRankCutEdge SmallMachineRankCutCollision SmallMachineRankBand SmallMachineRankWait \
    SmallMachineRankZeros SmallMachineRankMinusLift SmallMachineRankMinusRise \
    SmallMachineRankMinusBarrier SmallMachineRankMinusHigh SmallMachineRankMinus \
    SmallMachineRankMarker SmallMachineRankFlank SmallMachineRankExposure SmallMachineRankShift \
    SmallMachineRankHighFlank SmallMachineRankHighWait \
    CollatzReachableCut \
    CollatzMersenneAfterShadowRigidity CollatzMersenneMerges CollatzMersenneHard \
    CollatzMersenneHardLift CollatzMersenneHardRealization CollatzMersenneAncestors \
    CollatzTiltedCarry CollatzTiltedWidth CollatzTiltedRecord CollatzTiltedFamily \
    CollatzTiltedDensity CollatzTiltedChecks CollatzTiltedSparse CollatzTiltedDelay \
    CollatzAdaptiveProbe CollatzAdaptiveSeparation CollatzAdaptiveBranch CollatzAdaptiveMemory \
    CollatzParityWords CollatzRewriteBarrier CollatzMersenneShadow \
    CollatzMersenneShadowExitEntry CollatzMersenneShadowExit \
    CollatzMersenneRationalShadow CollatzMersenneSecondary CollatzMersenneShells \
    CollatzShadowTailTest CollatzWidthGrowth CollatzZeroTail CollatzTailControl \
    CollatzRosser CollatzUnitGuard CollatzDyadicGuard CollatzRegisterTable \
    CollatzSparseMachine CollatzIndependence CollatzTwoUnit CollatzReturnDensity \
    CollatzShortConjugacy CollatzPairedCollision CollatzTernaryHistory \
    CollatzHankelBox CollatzHankelGrowth CollatzRankExample \
    CollatzOrderJump CollatzRepeatOrder CollatzOrderDichotomy \
    CollatzSpanBound CollatzQuadratic CollatzLinearContinuation \
    CollatzBitRealize CollatzIntegerRigidity CollatzOrderBounds CollatzOrderExamples \
    CollatzSparseEvens CollatzBalancedPairs \
    CollatzPairDigits CollatzPairWindows CollatzPairCarry CollatzPairPascal \
    CollatzPairScale CollatzPairBitPlanes CollatzPairColumnBalance \
    CollatzPairGap CollatzPairCertificate CollatzPairOrder CollatzPairTests \
    CollatzPairNo11 CollatzPairNo11Rank CollatzPairNo11Order CollatzPairNo11Certificate \
    CollatzPairLocalRecoding CollatzPairIsolatedPulse CollatzPairRecodingBridge \
    CollatzPairLocalDescent CollatzPairRecodingPast CollatzPairFactorSeparation \
    CollatzInterleavedRepeats CollatzMarkerSchedule CollatzMarkerProjection \
    CollatzCycleWords CollatzBlockHandoffOffset CollatzCycleSpacing CollatzCycleSplit CollatzCycleComparators \
    CollatzCycleSyndromes CollatzCycleModuli CollatzCycleHull \
    CollatzAlternatingCertificate CollatzPeriodicCenters CollatzPeriodicDigitRules \
    CollatzAlternatingDescent CollatzAlternatingValuation CollatzAlternatingRank \
    CollatzNearestInteger CollatzNearestSigns \
    CollatzGapLanguage CollatzGapCorrection CollatzSeedBound CollatzGapWeight \
    CollatzGapOccupancy CollatzBalancedGaps CollatzMinimumSeed \
    CollatzParityBudget CollatzNaturalApprox CollatzThreeExit CollatzBoundedError
  do
    lean -o "$build_dir/$module.olean" "$module.lean"
  done
)
```

The two proofs over the real numbers use Mathlib. From a Mathlib `v4.29.0` checkout, fetch the needed compiled libraries with `lake exe cache get Mathlib.Data.Real.Archimedean Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity`. Set `NUMLOGIC` to the absolute path of this repository and run the following from the checkout. This builds the integer tests and real theorems together and reports the axioms used by the headline statements.

```sh
export NUMLOGIC=/absolute/path/to/numlogic
lake env bash -es <<'SH'
  build_dir=$(mktemp -d)
  trap 'rm -rf -- "$build_dir"' EXIT
  export LEAN_PATH="$build_dir:$LEAN_PATH"
  cd "$NUMLOGIC"
  for src in CollatzDescent CollatzDyadicGuard CollatzTwoUnit CollatzTernaryHistory \
    CollatzBalancedPairs CollatzNearestInteger CollatzNearestSigns \
    mathlib/CollatzNearestShadow mathlib/CollatzNearestEquivalence
  do
    lean -o "$build_dir/${src##*/}.olean" "$src.lean"
  done
  lean --stdin <<EOF
import CollatzNearestEquivalence
import CollatzNearestSigns
#print axioms CollatzNearestEquivalence.aligned_iff_nearest
#print axioms CollatzNearestEquivalence.decode_tube
#print axioms CollatzNearestEquivalence.no11_iff_nearest
#print axioms CollatzNearestShadow.isolated_ones_arcs
#print axioms CollatzNearestSigns.integer_shadow_iff
EOF
SH
```

## Exact-arithmetic experiments

A family certified by an affine identity applies to all lifts covered by that identity. A scan over a finite range checks that range.

### Second-block census

[CollatzSecondBlock.cpp](experiments/CollatzSecondBlock.cpp) counts ordered collisions after $k$ post-crest shortcuts and measures the following $k$ parities. The [saved CSV](experiments/CollatzSecondBlock.csv) covers both families through $k=28$. The `hard` rows sample the sparse family's parameter $n$. The `aligned` count includes the diagonal and counts collisions that are exact meetings. The `middle_energy` column measures collisions of the middle $k$ bits of $3^r$ before applying the shortcut map.

```sh
clang++ -O3 -std=c++17 CollatzSecondBlock.cpp -o /tmp/second-block
/tmp/second-block 1 28
```

The histogram uses 512 MiB at $k=28$. Use `1 15` for a quick check. [CollatzSecondBlockCheck.wls](experiments/CollatzSecondBlockCheck.wls) independently verifies every column through $k=12$ using the full exponents, modular powers and individual shortcut steps.

### Wolfram Language

Run scripts from the repository root with `WolframKernel -noinit -noprompt -script FILE.wls`. On macOS, if the kernel is absent from your path, use `/Applications/Wolfram.app/Contents/MacOS/WolframKernel`.

| File | Contents |
| --- | --- |
| [CollatzDescentExperiments.wls](experiments/CollatzDescentExperiments.wls) | Checks bit-bucket first drops subject to a step cap and refines affine descent certificates by parity. Accepts bounds such as `--bucket-max=8 --parity-depth=8` for a small run. |
| [CollatzSurvivorExperiments.wls](experiments/CollatzSurvivorExperiments.wls) | Counts survivors of fixed-width descent tests and constructs inverse examples with delayed first drops. |
| [CollatzMersenneExperiments.wls](experiments/CollatzMersenneExperiments.wls) | Searches exact exponent residues for synchronized mergers and scans a wider finite range of Mersenne exponent pairs. |
| [CollatzRewriteExperiments.wls](experiments/CollatzRewriteExperiments.wls) | Checks ternary lifts and smaller-source rewrites during the initial Mersenne ascent. |
| [CollatzMersenneTightening.wls](experiments/CollatzMersenneTightening.wls) | Audits merger coverage, bounded collision rigidity, reverse-word ancestors, and refined return and exit certificates in deep valuation classes. |
| [CollatzMersenneShadowExperiments.wls](experiments/CollatzMersenneShadowExperiments.wls) | Tests rational reference orbits and searches exact merger certificates in exponent valuation classes. |
| [CollatzMersenneHardFamilyExperiments.wls](experiments/CollatzMersenneHardFamilyExperiments.wls) | Lifts prescribed shrinking returns to parameter progressions and verifies the affine mergers and inverse costs. |
| [CollatzMersenneAfterShadowExperiments.wls](experiments/CollatzMersenneAfterShadowExperiments.wls) | Constructs and audits selected exits after a negative-cycle prefix, including a second halving delay. Loads and runs the hard-family audit first. |

### Python and data

The Python scripts use the standard library. For example, `python3 -B experiments/CollatzParityWords.py 2 -1` constructs a merger word for the pair $(x,9x-1)$.

| File | Contents |
| --- | --- |
| [CollatzParityWords.py](experiments/CollatzParityWords.py) | Constructs a dyadic refinement and two merging parity words for a pair of the form $(x,3^d x+c)$, optionally preserving a prescribed prefix. |
| [CollatzBalancedRecord.py](experiments/CollatzBalancedRecord.py) | Scans the odd states made by cutting low bits from powers of three and appending a one. Reproduce [the table](experiments/CollatzBalancedRecord.csv) with `python3 -B experiments/CollatzBalancedRecord.py --limit 4095 --jobs 4`. The scan includes candidate histories that cannot occur at the proposed starting exponent. |
| [CollatzTiltedFamily.py](experiments/CollatzTiltedFamily.py) | Scans the first $2^{20}$ parameters with `python3 -B experiments/CollatzTiltedFamily.py --bits 20` and compares the observed short-prefix counts to exact parity-word counts. |
| [CollatzTiltedSparse.py](experiments/CollatzTiltedSparse.py) | Run `python3 -B experiments/CollatzTiltedSparse.py` to verify the two three-bit families. Add `--weight 2 --family ones --audit-all` to replay every node of the two-bit certificate one step at a time. |
| [CollatzCrestClocks.py](experiments/CollatzCrestClocks.py) | Reproduces the clock bounds and longest common parity words, checks the logarithmic inequalities using rational arithmetic, and scans the 55% criterion. Run `python3 -B experiments/CollatzCrestClocks.py --budget-limit 10000` for the full range in the note. |
| [CollatzMersenneShadowSearch.py](experiments/CollatzMersenneShadowSearch.py) | Searches for modular mergers, secondary continuations, and nested or expanding return patterns after a rational reference prefix. Run it without arguments for its usage. |
| [CollatzMersenneShellSearch.py](experiments/CollatzMersenneShellSearch.py) | Lifts exact valuation classes, checks finite absorption bounds, and replays a fixed gap-two example. An optional integer argument sets a finite odd-exponent verification limit. |
| [CollatzOrderChecks.py](experiments/CollatzOrderChecks.py) | Computes exact rational recurrence orders with integer arithmetic, checks the first-entry formula and tests delayed failures of the Boolean constraint. |
| [CollatzGrowthChecks.py](experiments/CollatzGrowthChecks.py) | Checks the weighted and shifted identities on both machines, certifies Hankel ranks for seed 27 modulo 1009 and constructs all 4,096 words of 12 aligned gap pairs. |
| [CollatzPairChecks.py](experiments/CollatzPairChecks.py) | Checks all carry triangles through 11 pairs, reproduces the three-comparison bound and computes the least inputs for 21, 30 and 40 pairs in two ways. |
| [CollatzColumnBalance.py](experiments/CollatzColumnBalance.py) | Searches every pair, triple, and quadruple of distinct starts in a recorded aligned-pair word and verifies each strongest bound against the integer orbit. |
| [CollatzColumnBalanceSearch.py](experiments/CollatzColumnBalanceSearch.py) | Uses lattice reduction and integer optimization to discover nonnegative window weights. Requires NumPy, SciPy, and SymPy. |
| [CollatzColumnBalanceBreadth.py](experiments/CollatzColumnBalanceBreadth.py) | Counts how many distinct words satisfy the weighted tests and checks the scope of the resulting bounds. Requires SymPy. |
| [CollatzNearbyChecks.py](experiments/CollatzNearbyChecks.py) | Run `python3 -B experiments/CollatzNearbyChecks.py` to reproduce both million-input scans and the first six predicted five-cycles. |
| [CollatzRefinementCertificates.csv](experiments/CollatzRefinementCertificates.csv) | Saved table of 810 refinement certificates with parameters, source and target values, parity words, and affine offsets. |
