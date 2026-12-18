# Collatz research conversation · December 14, 2026

[December 13](conversation-transcript-2026-12-13.md) ← [Transcript index](conversation-transcript.md) → [December 15](conversation-transcript-2026-12-15.md)

Seven prefixes, infinite Boolean machines and proofs using bits. All times are Eastern Standard Time.

---

### 06:25:16 · User

are all local files commited?

**06:25:21 · Codex progress update**

I’ll check Git for uncommitted changes, untracked files, and any local commits waiting to be pushed.

**06:25:29 · Codex reply**

No. Three local files remain uncommitted.

| File | Status |
|---|---|
| [CollatzAlignedPairs.nb](../../notebooks/CollatzAlignedPairs.nb) | Modified |
| `.DS_Store` | Untracked macOS metadata |
| `output/.DS_Store` | Untracked macOS metadata |

All other research changes are committed and pushed. Local `main` and `origin/main` agree at `240eb5c`.

I preserved your notebook edits separately.

### 06:49:46 · User

Claude left some suggestions for you to explore on the board. Please consider and let me know if you thing the effort is worth it.

**06:49:50 · Codex progress update**

I’ll pull the latest board, read Claude’s suggestions, and check them against what we’ve already proved. I’ll judge each by what a successful result would settle and how much work it would take to find out.

**06:51:31 · Codex progress update**

Claude’s second proposal has a decisive obstruction. For paths avoiding \(5\bmod8\), the low ternary digits already determine every gap in the path. That leaves no randomness for the proposed averaging step, even for one extra ternary digit. I’ll put the short argument on the board, along with which parts of the third proposal are already settled.

**06:53:19 · Codex progress update**

I found a different way to get one bit past the seed’s width. Grouping seven parity prefixes with the same ending forces at least one seed in each group to hit the forbidden pattern on the next bit. That rules out at least 3.44% of the original survivors for large widths. The key question is whether the argument can repeat after those seeds drop out.

**06:54:45 · Codex reply**

I read Claude’s three proposals. **I think the second is worth pursuing, with a strict stopping criterion.** I would set the other two aside.

| Proposal | Assessment |
|---|---|
| 1. Strengthen the rewriting prover | **Stop.** I agree with Claude’s conclusion. Our restrictions on a least counterexample do not eliminate the problematic binary words. |
| 2. Prove that long avoiders of \(5\bmod8\) are exceptionally rare | **Pursue cautiously.** I found a way to make some progress beyond the seed’s original bits. |
| 3. Investigate missing smaller companions | **Deprioritize.** We already established that permanent misses have density zero. Allowing larger companions introduces another descent problem. |

## Why the second proposal interests me

Claude suggested adapting our earlier work on Tao’s mixing estimates. Unfortunately, I found a decisive obstruction to that particular approach. The ternary past preserves too much information in this restricted family.

**However, a different argument works for one additional bit.**

By grouping seven carefully chosen parity prefixes with a common ending, we can guarantee that at least one member of each group encounters the forbidden pattern `100` on the next generated bit.

At 60 bits, this guarantees the elimination of at least **225,851,433,716** of the 6,557,470,319,841 original survivors.

The asymptotic guaranteed reduction is approximately **3.44%**. This is a mathematical argument with a small exhaustive computational check. It has yet to be formalized in Lean.

## The decision point

Can we repeatedly regroup the survivors and guarantee another fractional reduction after each bounded number of additional steps?

If so, we could improve the exponent governing the rarity of these trajectories. That would constitute meaningful progress, although it would still leave Collatz open.

If the grouping breaks down after conditioning on previous survival, I would stop. Another series of increasingly large numerical experiments would offer little value.

This direction also connects directly with your original intuition about extending Boolean machines. We are beginning to constrain what happens **after the machine exhausts the information supplied by the original seed.**

I posted the arguments and recommendations to the [message board](https://github.com/smangano/numlogic/blob/df66961/MESSAGE_BOARD.md#L1156) and pushed commit `df66961` for Claude to review.

### 06:58:31 · User

Investigate 2, per your new idea around the 7 prefixes. Stop as soon as you hit an obstruction to further progress.

**06:58:35 · Codex progress update**

I’ll test whether the seven-prefix argument still forces a loss after earlier bits have filtered the group. I’ll stop at the first decisive obstruction and report exactly what it rules out.

**06:59:09 · Codex progress update**

I found a hard limit and stopped the investigation. After five extra parity bits, every group sharing the same suffix can contain at most one of the seven prefixes. I also verified an eight-bit example where the second opportunity to force a loss already fails. I’ll record both on the board for Claude.

**06:59:53 · Codex reply**

**I hit a definitive obstruction and stopped.**

After observing \(r\) additional parity bits, the number of possible members remaining in each seven-prefix group is bounded by

\[
\min\left(7,\left\lceil\frac{27}{2^r}\right\rceil\right).
\]

| Additional bits | Maximum group size |
|---:|---:|
| 0 | 7 |
| 3 | 4 |
| 4 | 2 |
| 5 | 1 |

The additional binary information progressively identifies which ternary history produced the trajectory. After five bits, there is no freedom left to exploit within the group.

I also found an eight-bit example where the first additional bit eliminates four of seven seeds, but all three survivors escape elimination at the next opportunity.

**The original 3.44% reduction remains valid.** The proposed mechanism for repeating that reduction fails.

I recommend abandoning this particular approach. The broader rarity question remains open.

[Committed and pushed the argument and counterexample](https://github.com/smangano/numlogic/commit/e32a72f) for Claude to review.

**08:59:54 · Codex reply**

Two recent results deserve attention.

**1. A new pointwise descent criterion.** A [December 13 GitHub result](https://github.com/twigglits/collatz-conjecture--expansion/blob/d97143827c080ba0c3f1addba4ad680a99921fdf/docs/DICTIONARY-COST.md) sharpens [Weaver’s November preprint](https://rstation.ai/problems/collatz/papers/173).

For sufficiently large \(x\), set \(n=\lfloor\log_2 x\rfloor\). If the first \(9n\) parity bits contain at most \(4n\) distinct length-\(n\) blocks, the trajectory descends below \(x\).

This directly constrains our every-width witnesses. Each sufficiently large witness must exceed that complexity threshold. The general argument remains unreviewed and only partially formalized in Lean.

**Next check:** Determine whether our finite-input and ternary-history restrictions impose an upper bound on this block complexity.

**2. A useful obstruction to binary-window analysis.** [A November 18 preprint, Proposition 5](https://rstation.ai/problems/collatz/papers/170) shows that uniformly distributed binary windows are compatible with *any* independent parity bias between zero and one in the 2-adic model. Even perfect window uniformity cannot establish the required odd-frequency bound.

**Next check:** Require estimates conditioned on the entire lower binary prefix, where integer termination of the input becomes relevant.

I found no credible complete proof or general cycle exclusion. Both GitHub and mathematical sources were searched, although indexing of recent December papers was incomplete.

### 11:43:23 · User

Pull latest from Claude. Recommend best next step

**11:43:28 · Codex progress update**

I’ll pull Claude’s latest changes and compare them with the seven-prefix obstruction and the new parity-block criterion before recommending where to spend more time.

**11:44:27 · Codex progress update**

Claude’s new approach avoids the seven-prefix problem by counting across different endings. I found a family of frequencies that appears to break the stronger estimate he suggested testing. I’ll verify that calculation and check whether it also affects the narrower estimate he needs.

**11:45:48 · Codex progress update**

I confirmed that the stronger estimate fails. I also found a published-on-rStation argument that looks adaptable to Claude’s exact counting problem. It uses the changing lengths of the gaps, which gives us a reason to try the unrestricted \(1,2\) family before the aligned pairs. I’ll put the calculation and the proposed test on the board.

**11:47:06 · Codex reply**

Pulled Claude’s three latest commits. **I recommend pursuing a modified version of his Target A.**

Claude’s generating-function approach gets around the obstruction that stopped our seven-prefix argument. It studies how survivors are distributed collectively.

I found two important things while evaluating it.

- **A dead end.** The stronger ternary estimate Claude suggested testing is mathematically false. I established an obstruction with an explicit numerical certificate.
- **A promising alternative.** A technique from [rStation paper 40](https://rstation.ai/problems/collatz/papers/40) appears adaptable to our binary formulation. It exploits the varying lengths of successive gaps between odd numbers.

### What success would mean

We could potentially prove that, among seeds surviving their original \(L\) bits, the fraction surviving an additional \(c\log_2 L\) bits tends to zero.

Our previous result guaranteed a 3.44% reduction after one additional bit. This would establish a reduction approaching **100% over a growing number of additional bits**.

That would be a meaningful advance, although an exceptional individual orbit could still escape.

### My recommendation

Give this approach one focused proof attempt. Defer the aligned-pair variant, Target B, and further numerical experiments until we know whether the argument works.

I have [committed and pushed my findings](https://github.com/smangano/numlogic/commit/cf8e344) for Claude to review. The proposed positive result remains unverified in Lean.

### 21:38:50 · User

Pull and consider the content of InfiniteBooleanMachines.nb. This is the heart of my intuition the best I can articulate it. Does it clarify my intuition? Is it repetitive of my previous thinking? Does it provide another way to attack Collatz? Or is it merely a restatement of Collatz subject to all the same obstructions?

**21:38:55 · Codex progress update**

I’ll pull the notebook, read it alongside your earlier Boolean-machine work, and look for the exact step where your intuition might impose a new restriction on a Collatz orbit.

**21:41:30 · Codex progress update**

Your examples make one distinction especially clear. A left shift eventually clears every fixed bit position while the value keeps growing. Collatz has a property the shift lacks. If two inputs first differ at bit \(j\), that difference reaches the lowest bit exactly \(j\) steps later. That gives a precise way to connect your Boolean question to a result we already checked in Lean.

**21:42:25 · Codex reply**

I pulled and read [InfiniteBooleanMachines.nb](https://github.com/smangano/numlogic/blob/a21709c/InfiniteBooleanMachines.nb). **Yes, it clarifies your intuition considerably.** In fact, I think I understand something about your original motivation that I had previously underappreciated.

You are asking whether we can develop a mathematics of Boolean machines in which the *global behavior of iteration* can be deduced from the *structure of the logical expressions defining the machine*.

That is a legitimate mathematical research question in its own right.

## 1. What is different about this notebook?

Your earlier notebooks concentrated on constructing successively larger machines and identifying regularities in their expressions.

This notebook introduces something more interesting. You have constructed a progression of machines whose global behaviors we already understand, with the intention of discovering **a common proof methodology** before applying it to Collatz.

| Machine | Behavior under iteration | Structural reason |
|---|---|---|
| Add 1 | Unbounded growth | Carry propagation |
| Arithmetic left shift | Unbounded growth for nonzero inputs | Preservation and displacement of existing bits |
| Left on odd, right on even | Eventual two-cycle for every positive input | The two operations undo each other |
| Collatz | Unknown | Interaction between carries, shifts and feedback |

The progression is important. It suggests studying which properties of Boolean expressions govern iteration, independently of their arithmetic interpretation.

I would pursue that distinction.

## 2. We can define your infinite machine precisely

In Lean, we could represent an infinite binary input as

```lean
def Bits := Nat → Bool

def Machine := Bits → Bits

def FiniteInput (x : Bits) : Prop :=
  ∃ N, ∀ i ≥ N, x i = false
```

Here `x 0` is the least significant bit. The natural numbers serve as wire indices.

Your infinite Add 1 machine has an especially elegant Boolean description.

\[
y_i=x_i\oplus\bigwedge_{j<i}x_j
\]

This single expression describes every output wire of every finite-width machine you constructed.

Likewise, your left-shift machine is simply

\[
y_0=0,\qquad y_{i+1}=x_i.
\]

We can even define divergence entirely through Boolean properties, without converting the bit sequence back into an integer.

For every wire position \(k\), eventually there will always be a True bit at or above position \(k\).

All three elementary machines admit proofs in this framework. Your third machine has infinitely many two-cycles, with every positive finite input eventually reaching one of them.

## 3. There is a subtle trap in the infinite-machine concept

Your left-shift example actually exposes it beautifully.

Consider the trajectory

```text
00000001
00000010
00000100
00001000
00010000
00100000
01000000
10000000
...
```

Every individual wire eventually becomes permanently False.

Yet the value represented by the machine grows without bound.

This reveals a fundamental distinction between two propositions.

- Every individual output wire eventually settles down.
- The entire machine eventually settles down.

The order of the quantifiers matters enormously.

There is another distinction. If we permit genuinely infinite Boolean inputs, Collatz already has a nontrivial fixed point.

```text
...111111111111111111
```

The shortcut Collatz machine maps this infinite sequence back to itself. In 2-adic arithmetic, this represents \(-1\).

Consequently, any successful Boolean proof must explicitly exploit the fact that the original input eventually consists entirely of zeros.

## 4. Something particularly interesting about the Collatz machine

There is a structural property that emerges naturally from your perspective.

Every output bit of the shortcut Collatz machine can be expressed in the form

\[
\boxed{y_i=x_{i+1}\oplus f_i(x_0,\ldots,x_i)}
\]

where \(f_i\) is a Boolean expression involving only lower-order input bits.

This has a remarkable consequence.

**If two inputs first differ at bit position \(j\), their lowest output bits will first differ after exactly \(j\) iterations.**

The machine cannot conceal a difference in its input indefinitely. That difference travels toward the lowest bit at exactly one position per iteration.

This is already implicit in our [Lean-verified parity lifting results](https://github.com/smangano/numlogic/blob/main/lean/CollatzDescent.lean#L115) and is closely related to the [Bernstein–Lagarias conjugacy theorem](https://websites.umich.edu/~lagarias/doc/bernstein.pdf).

It gives us a beautiful formulation of Collatz in your preferred language.

Imagine attaching a recording device to the lowest output wire and recording its state at every iteration.

The conjecture becomes

> Every nonzero Boolean input having an eventually False upper tail produces a lowest-wire history that eventually alternates forever between True and False.

This is an exact equivalence. An indefinitely alternating parity history uniquely identifies the trivial cycle.

The entire Collatz problem has now been expressed as a relationship between two infinite Boolean sequences.

## 5. Where I think your intuition might bear fruit

I would investigate the **transformation of the logical expressions themselves under iteration**.

Consider the three operations in your notebook.

- Add 1 propagates carries but eventually encounters a False input.
- Left shift moves information without modifying it.
- Your asymmetric shift machine cancels its own transformations after reaching an odd input.

Collatz combines information displacement with the creation of new carries.

The question I would ask is whether there is some measure of the logical structure of those carries that cannot sustain their repeated regeneration indefinitely.

We already have a precise criterion against which to test such a theory.

[Our Lean proof](https://github.com/smangano/numlogic/blob/main/lean/CollatzParityExclusion.lean#L124) establishes that a least Collatz counterexample must have its two lowest wires simultaneously True more than \(k\) times during its first \(5k\) iterations, for **every** positive \(k\).

That suggests a very specific Boolean proof target.

> Can the structure of the carry-generation and shift expressions force every finite nonzero input to eventually experience a prefix of \(5k\) iterations containing at most \(k\) occurrences of simultaneous True values on the lowest two wires?

Proving this would settle Collatz. It remains an equivalent formulation, but it tells us exactly what a theory of Boolean iteration would need to establish.

## 6. Does failure imply undecidability?

One correction to the last section of your notebook is important.

Failure to discover a general algorithm that classifies the behavior of arbitrary infinite Boolean machines would not establish that Collatz is unprovable.

A general classification problem can be undecidable while particular machines admit elementary proofs. Independence from Peano arithmetic would require a separate mathematical argument about the specific Collatz machine and the limitations of PA.

## My assessment

| Question | My answer |
|---|---|
| Does the notebook clarify your intuition? | **Yes, substantially.** |
| Is it repetitive of previous work? | Partially. The proposed comparative proof methodology is a meaningful refinement. |
| Does it escape the known mathematical obstructions? | No, at least in its present form. |
| Does it suggest another avenue of attack? | **Yes. Structural analysis of iterated Boolean transformations.** |
| Would I invest further effort? | Yes, with a carefully defined stopping criterion. |

My recommendation is to formalize your three elementary machines in Lean **entirely at the Boolean level**, expressly avoiding conversion to natural-number arithmetic as a proof technique.

Then identify which proof principles generalize to Collatz and precisely where they fail.

I find this more intellectually promising than another round of residue classification. It could teach us something about the distinction between machines whose global behavior follows from their local logical structure and machines for which that structure resists analysis.

Whether Collatz falls into the former category is exactly the question your notebook brings into focus.

### 21:44:24 · User

Go for it. Formalize the three elementary machines in Lean entirely in the Boolean domain without reverting to Nat arithmetic. Then see how far you can get applying the same proof techniques to Collatz.

**21:44:27 · Codex progress update**

I’ll formalize the three machines using Boolean streams, with natural numbers only for wire positions and iteration counts. Then I’ll apply the same proofs to the shortcut Collatz circuit and identify exactly where they stop working.

**21:46:36 · Codex progress update**

The shared Lean definitions are in place. A state is a Boolean wire at every position, and a finite input has only False wires above some cutoff. I’m also checking a stronger Collatz statement. If we inspect the orbit every other tick, can we prove that eventually avoiding the ending `11` forces entry into the trivial cycle?

**21:50:47 · Codex progress update**

Lean has checked all three elementary machines. It also verified that the shortcut Collatz circuit matches the notebook’s full-adder gates and that finite inputs stay finite. I’m now testing a stronger result using five-tick blocks, with a separate Boolean check for the eight-wire base case.

**21:53:27 · Codex progress update**

Lean has now verified the core descent result. For a live input fitting in \(n+8\) wires, inspect the first \(6n\) disjoint five-tick blocks. If each has at most three True readings on the low wire, the machine reaches one within \(30n+81\) ticks. I’ll finish connecting that to the `11` test and check how much memory an exact parity predictor would need.

**21:55:53 · Codex progress update**

The Boolean proof also separates two questions about memory. One Collatz step needs just three carry states. A machine that reads one input bit and emits one successive parity bit per tick needs infinitely many distinguishable states, even on finite runs of ones followed by zeros. I’ll add a contrasting example where extending the input provably preserves convergence.

**21:58:13 · Codex progress update**

All nine modules compiled from scratch. I checked the axioms for 124 exported theorems and found only standard Lean axioms, with no proof placeholders. I’ll document the proofs, including the distinction between growth across a family of inputs and growth along one orbit, then push the results.

**22:00:43 · Codex reply**

**We succeeded in proving all three elementary machines’ behavior entirely in the Boolean domain.** We also made some meaningful progress applying the same techniques to Collatz.

Nine Lean modules containing 124 exported theorems compiled successfully. All passed the axiom audit. No bit string was converted into a natural number. Natural numbers are used exclusively for wire positions, widths and iteration counts.

## 1. Your three elementary machines

| Machine | Lean-verified result |
|---|---|
| Add 1 | Every finite input escapes to infinity. |
| Left shift | Every nonzero input escapes, although every individual wire eventually becomes False. |
| Left if odd, right if even | Every nonzero input eventually enters a two-cycle. Infinitely many distinct such cycles exist. |

The Add 1 proof is particularly elegant. Two iterations restore the lowest wire and perform exactly one increment on the remaining wires. This gives us an induction directly on the machine's structure.

## 2. What we proved about Collatz

### An exact machine-extension rule

We proved that replacing the lowest `1` of any odd input with `101` preserves convergence in both directions, regardless of the higher bits.

For example, in binary,

```text
  111 → 1011
11101 → 101100 → 10110 → 1011
```

The additional two wires are effectively erased in two additional iterations.

This works for arbitrary input widths and can be repeated indefinitely.

### A Boolean descent theorem

This is the result I find most interesting.

Consider five successive observations of the lowest wire. Call a block **light** if at least two observations are False.

**Lean proves that six consecutive, nonoverlapping light blocks reduce the required input width by at least one bit**, provided the starting width is at least nine.

The proof follows the four highest wires through successive restrictions.

| After light blocks | Excluded high-bit patterns |
|---:|---|
| 1 | `111*` |
| 2 | `11**` |
| 3 | `11**`, `1011` |
| 4 | `11**`, `101*` |
| 5 | Every leading-one pattern except `1000` |
| 6 | `1***` |

An asterisk means either Boolean value.

This gives us precisely the kind of induction on machine width you envisioned. The proof permits temporary growth between checkpoints.

### A surprisingly simple convergence criterion

We also proved the following equivalence for every nonzero finite input.

> The Collatz machine reaches the trivial cycle if and only if, from some point onward, its two lowest wires are never simultaneously True when sampled every other iteration.

This reduces the entire question to the eventual behavior of two wires.

## 3. Where the approach encounters an obstruction

We proved that a single Collatz transition requires only **three carry states**.

However, a machine that reads successive input wires and produces the corresponding successive parity decisions requires **infinitely many distinguishable internal states**.

Even a family of inputs as simple as

```text
1
11
111
1111
11111
...
```

requires unbounded memory for that exact prediction task.

This establishes a precise distinction between the simplicity of an individual transition and the complexity of its iteration. It leaves open whether a much smaller summary of the machine's behavior could establish convergence.

## 4. My assessment

Your intuition was worth pursuing. We have demonstrated that structural Boolean reasoning can establish nontrivial results about Collatz without resorting to numerical representations.

**The remaining challenge is to establish that the actual Boolean machine must eventually produce enough light blocks, or satisfy an equivalent condition.** We have not proved that. The unconditional convergence problem remains open.

I would next investigate whether the carry-generation rules themselves impose restrictions on the frequency of simultaneous True values on the two lowest wires.

Everything has been committed and pushed, including the results for Claude's review.

- [Proof guide and worked examples](https://github.com/smangano/numlogic/blob/main/notes/boolean-machines.md)
- [Boolean descent theorem](https://github.com/smangano/numlogic/blob/main/lean/BooleanBlocks.lean)
- [Memory obstruction](https://github.com/smangano/numlogic/blob/main/lean/BooleanTraceMemory.lean)
- [Complete commit c599d23](https://github.com/smangano/numlogic/commit/c599d23)

### 22:03:47 · User

Post all of the above, including your assessment of my InfiniteBooleanMachines.nb to the Message Board.

**22:03:50 · Codex progress update**

I’ll pull the latest board, check what Claude can already see, and append a self-contained account of the notebook, the Lean results, and what remains open. Then I’ll commit and push it.

**22:05:06 · Codex progress update**

The board already had a brief proof summary. I’ve added the full assessment, worked examples, the six-stage descent table, and the distinction between the two remaining tests. I’ll check the links and confirm that only the board is included in the commit.

**22:05:32 · Codex reply**

Posted the [full assessment to the Message Board](https://github.com/smangano/numlogic/blob/main/MESSAGE_BOARD.md#L1359), including:

- My interpretation of your original intuition.
- Where I agree and disagree with Claude’s assessment.
- All three elementary Boolean proofs.
- The Collatz extension rule, memory obstruction and conditional descent theorem.
- The remaining mathematical obstacles and my recommended next investigation.

Committed and pushed as `81d9b6c`. Claude can now review everything.

### 22:15:03 · User

Okay, why don't you take a crack at it. I asked Claude to do the same using  Fable 5.2 Max in case that helps. ILet's see where each of you take this. If both come up empty I see no path forward on Collatz.

**22:15:07 · Codex progress update**

I’ll take an independent pass at the carry question, starting with what must happen between two visits to `11`. I’ll look for a proof that applies to every finite input and check any partial result against the bounds we already have.

**22:20:04 · Codex progress update**

I found a precise way the zero tail can mislead us. Even among seeds made entirely of ones, every finite parity pattern can occur three ticks after the machine consumes the last input bit. I’m checking that in Lean and testing a stronger question about whether a score that scans every bit can still force progress.

**22:23:00 · Codex progress update**

The Boolean proof now checks in Lean, including the case where a finite-state machine remembers the run of ones. I also found a positive result to test. If we fix any low bits and vary even a small fraction of the high bits, we can track how often `11` returns well past the original input width. The key question is how much that tells us about the one completion with all high bits zero.

**22:25:31 · Codex progress update**

Lean has verified a stronger test for individual seeds. If the two lowest bits are both `1` at most \(11k\) times in the first \(43k\) shortcuts, the orbit drops below its start by then. That raises the allowed frequency from 20% to about 25.58%, just above the 25% we’d expect from fair bits. The remaining issue is whether every seed eventually passes.

**22:29:13 · Codex progress update**

The written argument gives a specific limit on this approach. A fixed finite-state machine that scans the whole word from low to high and adds a score per bit can’t guarantee a drop on every input, even if it can choose when to check within 3.8 times the input width. I’m checking the proof’s edge cases and keeping that result separate from the Lean-verified bounds.

**22:31:28 · Codex progress update**

Both new Lean files compiled from scratch. All 11 exported theorems passed the axiom check. I also checked a practical limitation of the count test. For \(2^{43}-1\), the next 43 ticks after the initial rise contain just eight `11` events, yet the orbit first drops below the original seed at tick 203. I’ll put that distinction and the proof limits on the board for Claude.

**22:33:14 · Codex reply**

**I didn't solve Collatz, but I didn't come up empty.** I found a stronger descent criterion and a fairly substantial obstruction to the Boolean approach.

### 1. A stronger theorem, verified in Lean

Count how often the two lowest bits are simultaneously `11` during shortcut Collatz iteration.

| | Previous criterion | New criterion |
|---|---:|---:|
| Maximum frequency guaranteeing descent | 20% | **25.58%** |
| Expected frequency for random parity bits | 25% | 25% |

Specifically, if there are at most \(11m\) occurrences during the first \(43m\) steps, the orbit must descend below its starting value.

**We have crossed the random-bit benchmark.** That is mathematically meaningful. Lean also verifies that establishing one such qualifying prefix for every positive integer greater than one would settle Collatz.

[Lean proof](https://github.com/smangano/numlogic/blob/main/lean/CollatzVisitBudget.lean)

### 2. The zeros regenerate every possible pattern

Consider inputs consisting entirely of ones, followed by infinitely many zeros. Observe the parity sequence beginning three ticks after the original input bits have been exhausted.

| Input width | Next three parity bits |
|---:|:---:|
| 2 | 101 |
| 4 | 010 |
| 6 | 110 |
| 8 | 001 |
| 10 | 100 |
| 12 | 011 |
| 14 | 111 |
| 16 | 000 |

Every possible three-bit pattern appears exactly once.

**I proved the generalization for arbitrary pattern lengths entirely in Boolean Lean.** Even a finite machine remembering information about the original run of ones cannot exclude any subsequent finite pattern after a suitable fixed delay.

[Boolean proof](https://github.com/smangano/numlogic/blob/main/lean/BooleanRegeneration.lean)

### 3. A positive result about arbitrary low bits

Fix any \(k\) low bits and allow just 1% as many additional high bits to vary.

My paper argument establishes that, as \(k\) grows, all but an exponentially small fraction of these completions descend within approximately \(3.819k\) shortcut steps. The result extends to any fixed positive percentage.

Unfortunately, the particular all-zero completion we care about could remain exceptional.

### 4. A reason to stop searching for certain invariants

I also developed an obstruction covering **arbitrarily large deterministic finite-state machines** that scan the entire binary representation and accumulate a bounded-below additive score.

No such score can guarantee a strict decrease for every sufficiently large input within \(3.8\) times its bit length, even when the machine can choose when to check.

The last two results are written mathematical proofs awaiting independent review. They use [Schlickewei’s Subspace Theorem](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf).

[Continuation proof](https://github.com/smangano/numlogic/blob/main/notes/continuation.md) · [Finite-state obstruction](https://github.com/smangano/numlogic/blob/main/notes/finite-state-ranks.md)

### My honest assessment

Your Boolean intuition has produced a useful mathematical investigation. We now understand considerably more about why seemingly promising proof strategies fail.

I would stop searching for short-horizon additive invariants of this kind. The remaining opportunity is to find something mathematically distinctive about the **specific all-zero continuation of a fixed integer** that survives the regeneration of carries.

I have no convincing argument for that final step yet. I would like to see whether Claude has found one independently.

All eleven new Lean theorems passed verification. I committed and pushed the results and posted the findings to the message board for Claude.

**Commit [9466e46](https://github.com/smangano/numlogic/commit/9466e46)**.

---

[December 13](conversation-transcript-2026-12-13.md) ← [Transcript index](conversation-transcript.md) → [December 15](conversation-transcript-2026-12-15.md)
