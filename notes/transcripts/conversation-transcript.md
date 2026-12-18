# Collatz research conversation

[First message](#december-3-2026) · [Hidden information](conversation-transcript-2026-12-17.md#hidden-information) · [Research history (PDF)](../../output/pdf/collatz-research-history.pdf) · [Message board](../../MESSAGE_BOARD.md)

This archive follows the conversation from the first notebook request on December 3 through the transcript request on December 17, 2026, at 19:07:49 Eastern Standard Time. It includes **274 user messages, 273 Codex replies and 892 progress updates**. The December 3 and 4 exchanges begin below the index. Each later date opens a separate file.

The messages record ideas as they developed. Some claims were challenged or corrected later. Use the [project README](../../README.md) for the status of the results.

| December 2026 | Topics | Messages |
|---|---|---:|
| [3](#december-3-2026) | Mathematica notebooks, Jacobsthal numbers, descent and parity words | 120 |
| [4](#december-4-2026) | Extending Boolean machines, the binary tail and the first paper | 90 |
| [5](conversation-transcript-2026-12-05.md) | General Boolean machines and divergence | 11 |
| [6](conversation-transcript-2026-12-06.md) | Independent approaches to Collatz | 4 |
| [11](conversation-transcript-2026-12-11.md) | The 7/13 bound, independence, binary and ternary arithmetic, and the five-row criterion | 211 |
| [12](conversation-transcript-2026-12-12.md) | Aligned pairs, solver checks, Claude’s contributions and bit windows | 120 |
| [13](conversation-transcript-2026-12-13.md) | Counting machines, ranking functions, inverse trees and density | 95 |
| [14](conversation-transcript-2026-12-14.md) | Seven prefixes, infinite Boolean machines and proofs using bits | 42 |
| [15](conversation-transcript-2026-12-15.md) | Small machines, carry switches, rational cycles and obstacles to proof | 273 |
| [16](conversation-transcript-2026-12-16.md) | Proof complexity, finite-state rankings, ordinal height and circuit statistics | 257 |
| [17](conversation-transcript-2026-12-17.md) | Ranking depth, fixed windows, matched machines and hidden information | 216 |

All times are Eastern Standard Time. Only dates with messages appear. The archive preserves the wording of the visible exchanges, including older proposals and typos. It omits command logs, internal records and attachment contents. File links use repository paths where possible. Local files outside the repository are identified by name. The first 203 entries are preserved from the original December 4 transcript.

[First paper source](../../paper/mersenne-post-crest.tex) · [First paper PDF](../../output/pdf/mersenne-post-crest.pdf)

## December 3, 2026

### 19:39:52 · User

Analyze and summarize the Mathematica notebooks in this project folder

**19:39:54 · Codex progress update**

I’ll inventory the Mathematica notebooks, extract their structure and code, then summarize each notebook and the project-wide workflow. I’ll also flag dependencies, generated outputs, and anything that looks stale or incomplete.

**19:40:23 · Codex progress update**

There are 25 notebooks, almost all centered on Collatz, plus Boolean-circuit experiments and two later side explorations. The README contains only the project name, so I’m reconstructing intent from notebook cells and saved outputs; a Wolfram kernel is not configured, so runtime validation will be limited to static analysis.

### 19:41:43 · User

there is definitly a wolfram kernal on this box as it is used in the Leibniz project

**19:41:46 · Codex progress update**

You’re right—I only established that `wolframscript` could not auto-discover its kernel. I’ll locate the configured kernel used by Leibniz and rerun the notebooks through it where practical, which will materially strengthen the analysis.

**19:43:10 · Codex progress update**

The kernel is at `/Applications/Wolfram.app/Contents/MacOS/WolframKernel`. It launches through `wolframscript`, but startup is taking unusually long; I’m checking whether it is waiting on licensing or first-run initialization before attempting notebook evaluation.

**19:44:20 · Codex progress update**

Confirmed: the licensed Wolfram 15.0.1 kernel runs correctly via the direct Leibniz-style invocation. I’ll use it to parse notebooks inertly and to execute only focused, bounded validation checks—not blindly evaluate every scratch cell, since several depend on missing state or contain potentially unbounded Collatz loops.

**19:46:46 · Codex progress update**

Kernel-backed checks are complete: all 25 notebooks parse successfully; I also independently verified the high-bit one-step invariant through 20 bits and the Jacobsthal bucket formulas. One concrete error emerged: `c2[n] := Floor[2^(n-3)/3]` is off by a factor of two; the demonstrated case-2 counts match `Floor[2^(n-2)/3]`.

**19:48:03 · Codex reply**

I analyzed all 25 notebooks using the installed Wolfram 15.0.1 kernel for inert parsing and bounded validation.

Bottom line: this is a coherent research archive exploring the accelerated Collatz map as Boolean circuits, but it does not prove the Collatz conjecture. The strongest outputs are finite-width circuit verification and the bucket/Jacobsthal counting result.

## Project arc

The central map is:

\[
T(n)=
\begin{cases}
n/2,& n\text{ even}\\
(3n+1)/2,& n\text{ odd}.
\end{cases}
\]

The notebooks progress through:

1. Numerical trajectories and binary plots.
2. Truth-table synthesis of output-bit Boolean formulas.
3. Guessed recurrences for formulas at increasing bit widths.
4. Symbolic composition and finite-width convergence checks.
5. A later, largely separate bucket/Jacobsthal analysis.

Most Collatz work dates from 2019–2020. The Fermat and volume-curve notebooks are unrelated 2023 experiments.

## Notebook summary

| Notebook | Purpose and status |
|---|---|
| [Collatz.nb](https://github.com/smangano/numlogic/blob/5b90a960e439ba402b3708e2d7ef1b5e3911b3a7/notebooks/Collatz.nb) | Numerical trajectories, binary visualizations, and Boolean transitions for widths 2–7. Not standalone; outputs are stripped and several definitions come from other notebooks. |
| [CollatzData.nb](https://github.com/smangano/numlogic/blob/5b90a960e439ba402b3708e2d7ef1b5e3911b3a7/notebooks/CollatzData.nb) | Data-mining scratchpad for bit counts, stopping times, and transition rules. Contains hand-pasted data, undefined dependencies, and malformed cells. |
| [CollatzLogic.nb](https://github.com/smangano/numlogic/blob/5b90a960e439ba402b3708e2d7ef1b5e3911b3a7/notebooks/CollatzLogic.nb) | Core truth-table experiment generating `rules1` through `rules11`. Finds stable lower-bit patterns, but repeatedly overwrites definitions and contains an unnecessary loop that greatly inflates computation. |
| [CollatzLogicGenerator.nb](https://github.com/smangano/numlogic/blob/5b90a960e439ba402b3708e2d7ef1b5e3911b3a7/notebooks/CollatzLogicGenerator.nb) | Encodes the observed highest-bit recurrence using `collatzHighBit`, `collatz2nHighBit`, `new2`, and `incr`. Experimental and unproved; no saved verification outputs. |
| [CollatzPatterns.nb](https://github.com/smangano/numlogic/blob/5b90a960e439ba402b3708e2d7ef1b5e3911b3a7/notebooks/CollatzPatterns.nb) | Pattern mining for recursive `high2` and `high3` formulas. Ends with incomplete definitions and an aborted `high3[500]`, exposing expression-growth limits. |
| [CollatzFinal.nb](https://github.com/smangano/numlogic/blob/5b90a960e439ba402b3708e2d7ef1b5e3911b3a7/notebooks/CollatzFinal.nb) | Large laboratory notebook developing `high1/high2/high3`, symbolic iteration, and proof attempts. Despite its name, it contains aborted runs, stale outputs, global-state dependencies, and an apparent indexing bug. |
| [ProofOfCollatz.nb](https://github.com/smangano/numlogic/blob/5b90a960e439ba402b3708e2d7ef1b5e3911b3a7/notebooks/ProofOfCollatz.nb) | Earlier exposition of the recursive bit generator. Contains useful finite checks but an unfinished induction, undefined helpers, and the typo `n_Intger`. |
| [CollatzConsise.nb](https://github.com/smangano/numlogic/blob/5b90a960e439ba402b3708e2d7ef1b5e3911b3a7/notebooks/CollatzConsise.nb) | Best conceptual overview. Defines `collatzTLogic`, symbolic evaluation, `collatzProof[k]`, high-bit observations, and cycle experiments. Still a draft with TODOs, six saved error messages, and inconsistent saved output. |
| [CollatzProofs.nb](https://github.com/smangano/numlogic/blob/5b90a960e439ba402b3708e2d7ef1b5e3911b3a7/notebooks/CollatzProofs.nb) | Hand-worked finite proofs for 2–5-bit ranges. The 2–4-bit cases are plausible finite case analyses; the 5-bit section is unfinished and switches to numerical tracing. |
| [collatz3Proof.nb](https://github.com/smangano/numlogic/blob/5b90a960e439ba402b3708e2d7ef1b5e3911b3a7/notebooks/collatz3Proof.nb) | Symbolically composes the map for the 3-bit range until it reaches a smaller state and prints `"QED"`. A finite certificate contingent on external definitions, not a general proof. |
| [ProvingCollatzRecurrence.nb](https://github.com/smangano/numlogic/blob/5b90a960e439ba402b3708e2d7ef1b5e3911b3a7/notebooks/ProvingCollatzRecurrence.nb), [ProvingCollatzRecurrence2.nb](https://github.com/smangano/numlogic/blob/5b90a960e439ba402b3708e2d7ef1b5e3911b3a7/notebooks/ProvingCollatzRecurrence2.nb) | Build \(3n+1\) using Boolean full adders. This is the most principled route to deriving the recurrence, but neither notebook completes the derivation or induction. |
| [proof1forcollatz.nb](https://github.com/smangano/numlogic/blob/5b90a960e439ba402b3708e2d7ef1b5e3911b3a7/notebooks/proof1forcollatz.nb) | Prose lemma that \(3n+1\) has at least two zero binary digits for odd \(n\). Essentially correct, but the second zero need not be trailing, so it gives no additional factor-of-two contraction. |
| [BoolProb.nb](https://github.com/smangano/numlogic/blob/5b90a960e439ba402b3708e2d7ef1b5e3911b3a7/notebooks/BoolProb.nb) | Estimates densities of Boolean formulas and observes quantities approaching \(1/3\). Depends on absent definitions and makes structural independence assumptions that require care. |
| [BooleanAdder.nb](https://github.com/smangano/numlogic/blob/5b90a960e439ba402b3708e2d7ef1b5e3911b3a7/notebooks/BooleanAdder.nb) | Symbolic full-adder and ripple-carry experiments. Potentially useful infrastructure, but it depends on undefined `symbolic2Matrix` and contains inconsistent saved output. |
| [CollatzCycles.nb](https://github.com/smangano/numlogic/blob/5b90a960e439ba402b3708e2d7ef1b5e3911b3a7/notebooks/CollatzCycles.nb) | Symbolic iteration and pairwise cross-term checks. Almost the entire notebook is a large saved matrix; it produces no explicit cycle theorem. |
| [CollatzJacobsthalNumbers.nb](../../notebooks/CollatzJacobsthalNumbers.nb), [scratch version](https://github.com/smangano/numlogic/blob/5b90a960e439ba402b3708e2d7ef1b5e3911b3a7/notebooks/CollatzJacobsthalNumbers-scratch.nb) | Most self-contained mathematical result: classifies one-step transitions between power-of-two buckets and connects counts to Jacobsthal numbers. The scratch notebook provides exploratory provenance. |
| [ColatzTest.nb](https://github.com/smangano/numlogic/blob/5b90a960e439ba402b3708e2d7ef1b5e3911b3a7/notebooks/ColatzTest.nb), [ColatzTes.nb](https://github.com/smangano/numlogic/blob/5b90a960e439ba402b3708e2d7ef1b5e3911b3a7/notebooks/ColatzTes.nb) | MUnit tests for an external `CollatzBinary.m` package that is absent from the repository. One notebook records `25 → 46` instead of 38; the later one saves two passing tests through 7 bits. |
| [bcolatzScratch.nb](https://github.com/smangano/numlogic/blob/5b90a960e439ba402b3708e2d7ef1b5e3911b3a7/notebooks/bcolatzScratch.nb) | Alternative/base-3 experiment. Mostly disconnected and depends on numerous undefined symbols. |
| [BooleanLogicAndCollatz.nb](https://github.com/smangano/numlogic/blob/5b90a960e439ba402b3708e2d7ef1b5e3911b3a7/notebooks/BooleanLogicAndCollatz.nb) | Unfinished journal-article template with an abstract and headings but mostly stock placeholders; no executable code. |
| [Fermat.nb](../../notebooks/Fermat.nb) | Unrelated expansion of binary polynomial forms resembling \(A^2+B^2=C^2\) and cubic equations. It neither constrains digits to Boolean values nor solves or proves anything; equations are inconsistent between cells. |
| [volumecurves.nb](https://github.com/smangano/numlogic/blob/5b90a960e439ba402b3708e2d7ef1b5e3911b3a7/notebooks/volumecurves.nb) | Unrelated quartic “Monday” and “Tuesday” volume curves. No source data, units, fit procedure, or interpretation. |
| [scratchBoolean.nb](https://github.com/smangano/numlogic/blob/5b90a960e439ba402b3708e2d7ef1b5e3911b3a7/notebooks/scratchBoolean.nb) | Empty notebook. |

## Mathematical assessment

The result `h1[k] && h2[k] == False` is valid as a one-step fact. For a \(k\)-bit input, a growing odd output satisfies

\[
2^k \leq T(n) \leq 3\cdot2^{k-1}-1,
\]

so its two highest bits are `10`, never `11`. This does not imply eventual descent: it only constrains one step.

Likewise, `collatzProof[k]` verifies a particular finite bit width, with a bounded iteration count. Proving this separately for selected \(k\) does not establish a uniform result for every \(k\).

The missing mathematical steps are:

- a rigorous derivation of `collatzTLogic[k]` for arbitrary \(k\), rather than pattern extrapolation;
- a uniform argument that every symbolic trajectory eventually loses a bit;
- a justification that survives arbitrary repeated iteration, not just one-step growth constraints.

## Concrete verified issue

In `CollatzJacobsthalNumbers.nb`, this definition is wrong:

```wl
c2[n_] := Floor[2^(n - 3)/3]
```

Kernel checks show that, for \(n\ge2\), the demonstrated same-bucket count is:

```wl
Floor[2^(n - 2)/3]
```

For example, at \(n=7\), the notebook’s formula gives 5 while the actual count is 10.

The nearby statement that `(3n+1)/2 < 4n` prevents jumping beyond the next bucket is also insufficient. The required bound is `(3n+1)/2 < 2n`.

## Reproducibility

The repository currently behaves more like a personal research archive than an executable project:

- The README contains only `# numlogic`.
- Definitions are distributed across notebooks without declared load order.
- Many cells rely on `%`, `Out[n]`, or shared kernel state.
- The `CollatzBinary.m` package used by tests is missing.
- Several saved outputs no longer match their current input definitions.
- Large generated outputs obscure the relatively small amount of reusable code.

All 25 notebook expressions parsed successfully. They contain 1,266 input cells, 504 saved output cells, seven saved message cells, and six MUnit test cells. I used bounded kernel checks for the key invariants rather than evaluating every notebook top-to-bottom. No project files were changed.

### 19:53:08 · User

Can you find a way to tighten up the logic?

**19:53:13 · Codex progress update**

I’ll look for a direct derivation of the Boolean bit rules from the Collatz formula, then check how far that gets the notebooks’ descent argument.

**19:55:03 · Codex progress update**

I found a single Boolean update that replaces the three separate high-bit recurrences. It follows directly from the arithmetic, and Wolfram confirmed agreement with the notebook’s generator for widths 1 through 13. I’ll also check whether the descent test can be stated more precisely.

**19:56:27 · Codex reply**

Yes. The three separate high-bit recurrences in [CollatzConsise.nb](https://github.com/smangano/numlogic/blob/5b90a960e439ba402b3708e2d7ef1b5e3911b3a7/notebooks/CollatzConsise.nb#L1110) can be replaced by one Boolean update derived directly from the accelerated Collatz map. The same analysis exposes a flaw in how the notebook tests descent.

### One update for every bit width

Build the input from its low bits upward. When adding the next high bit \(s\), write the new input as \(u+s2^{k-1}\), where \(u\) contains the previous \(k-1\) bits and \(p=u\bmod 2\). Adding the high bit preserves parity, so both branches of the map give

\[
T(u+s2^{k-1})=T(u)+s(1+2p)2^{k-2}.
\]

This proves the notebook’s observation that the lower \(k-2\) output bits carry over. Let \(a,b\) be the two highest bits of the previous output, padded to \(k\) bits. The three new high bits are the binary digits of \(2a+b+s(1+2p)\). Since \(2a+b\le2\), and it is zero when \(p=0\), the update simplifies to:

```wl
{
  s && (a || b),
  (!s && a) || (s && p && !a && !b),
  Xor[s, b]
}
```

Start with `{p, False}` for the one-bit input, then replace the top two output bits with this triple at each extension. This gives an inductive construction for every width. It also directly proves that the two highest output bits are mutually exclusive.

Wolfram confirmed agreement with arithmetic for every input through 12 bits and symbolic equivalence to the `CollatzConsise.nb` generator through 13 bits. The earlier generator does have a concrete discrepancy: on the zero-padded 11-bit input 681, it predicts bit 10 is set, but \(T(681)=1022<1024\). [CollatzLogicGenerator.nb](https://github.com/smangano/numlogic/blob/5b90a960e439ba402b3708e2d7ef1b5e3911b3a7/notebooks/CollatzLogicGenerator.nb#L356)

### Test first descent for each input

The current `collatzProof[k]` looks for a **single iteration** when every input is below \(2^{k-1}\). It returns `False` at \(k=2\) because its input set includes both 1 and 2. They alternate, so they are never both below 2 at the same time. The actual two-bit inputs, 2 and 3, each reach 1 within five steps. [CollatzConsise.nb](https://github.com/smangano/numlogic/blob/5b90a960e439ba402b3708e2d7ef1b5e3911b3a7/notebooks/CollatzConsise.nb#L4817)

The induction needs each exact \(k\)-bit input to cross below \(2^{k-1}\) **at least once**. For a bounded symbolic check, ask whether any starting input stays at or above that threshold at *every* step through a bound \(B\). If that condition is unsatisfiable, the whole bucket is certified. I checked this numerically for the 10-bit bucket: every start drops below 512 within 84 accelerated steps, and 937 takes all 84.

The one-step circuit now has an all-width derivation. The remaining Collatz problem is to prove that a finite first-descent bound exists for every bucket.

### 19:57:12 · User

Would it help to express this in Lean?

**19:57:20 · Codex progress update**

I’ll check whether Lean can verify the arithmetic step and the descent criterion with a small formalization. That should show what it adds to the Wolfram work.

**19:59:30 · Codex reply**

Yes. Lean can certify the Boolean update for arbitrary widths and pin down exactly what a finite descent check proves.

I checked three claims in Lean 4.29:

- **Bit update.** Adding a high input bit preserves the lower output bits, and the three Boolean formulas compute the new high bits. The proof works for arbitrary widths.
- **Descent criterion.** The Collatz conjecture is equivalent to every starting value above 1 eventually reaching a lower bit-length bucket. Different starting values may descend at different times.
- **Finite certificate.** Every 10-bit starting value drops below 512 within 84 accelerated steps. The starting value 937 first drops below 512 at step 84, so the bound is sharp.

I’d use Wolfram to explore patterns and propose bounds, and Lean to certify the resulting claims. The remaining mathematical challenge is to prove that every bucket has a finite descent bound.

### 20:01:30 · User

One notebook CollatzJacobsthalNumbers.nb found a relationship t Jacobsthal numbers that I have been unable to explain. Can you shed any light on this?

**20:01:52 · Codex progress update**

I’ll trace the notebook’s “case 3” count back to the odd-input formula. That should explain why the Jacobsthal numbers appear and where the parity correction comes from.

**20:02:42 · Codex reply**

Yes. The Jacobsthal numbers appear because the odd Collatz branch produces outputs spaced by **3**, while the bucket boundary is a power of **2**. Powers of two alternate between remainders 1 and 2 modulo 3. That alternation explains exactly when the notebook gets \(J_{k-1}\) and when it gets \(J_{k-1}+1\). [CollatzJacobsthalNumbers.nb](../../notebooks/CollatzJacobsthalNumbers.nb#L865)

Let \(N=2^{k-1}\), so the \(k\)-bit bucket runs from \(N\) to \(2N-1\). Write its odd inputs starting from the top as \(x=2N-1-2r\). The shortcut step gives

\[
T(x)=\frac{3x+1}{2}=3N-1-3r.
\]

The output gains a bit exactly when \(T(x)\ge 2N\), or \(3r\le N-1\). So the notebook’s `case3` count is the number of multiples of 3 in \(0,\ldots,N-1\), including zero. That gives \(\lceil N/3\rceil\).

Now put \(m=k-1\). The Jacobsthal number \(J_m=(2^m-(-1)^m)/3\) counts the integers **congruent to 1 modulo 3** in that same interval. Each complete triple contributes one number to both counts. The difference comes from the leftover entries:

- If \(m\) is even, \(2^m\equiv1\pmod3\). The leftover has residue \(0\), so `case3` is \(J_m+1\).
- If \(m\) is odd, \(2^m\equiv2\pmod3\). The leftovers have residues \(0\) and \(1\), so `case3` is \(J_m\).

For example, at \(k=5\) the interval is \(0,\ldots,15\). There are six multiples of 3, but only five numbers congruent to 1 modulo 3. That’s the notebook’s `case3[5] = 6` versus \(J_4=5\).

The apparent exception at \(k=1\) comes from the enumeration starting at `2^(k-1)+1`, which skips the only input, \(1\). Since \(T(1)=2\), the true up-count is 1, and the same formula covers that case too. [Enumeration cell](../../notebooks/CollatzJacobsthalNumbers.nb#L695)

### 20:04:01 · User

so this is not really mathematically interesting in the context of Collatz?

**20:04:15 · Codex reply**

It’s a neat exact result about Collatz. I’d put most of the weight on the **transition count**, with the Jacobsthal numbers explaining its alternating rounding. Approximately one third of the integers in a large bit-length bucket gain a bit, and exactly half lose one. That gives negative average bit-length drift for a uniformly chosen starting value in the bucket.

The catch is that a Collatz trajectory doesn’t resample uniformly from each bucket it visits. Take \(21\to32\to16\) and \(31\to47\to71\). Both start with a five-to-six-bit jump. The first immediately gives that bit back, while the second gains another. The Jacobsthal count puts both starts in the same class, even though their next moves go in opposite directions.

So I’d keep it as an exact benchmark for the notebook’s Boolean growth rule. The more interesting Collatz question is how much the **previous transitions** tell you about the next one. That’s where tracking residues or parity sequences can reveal structure that the bucket totals leave out.

### 20:06:15 · User

Can you attempt a proof of a finite decent bound using Mathematica experiments and Lean formalization

**20:06:30 · Codex progress update**

I’ll use Mathematica to measure first descent and search for residue classes with a provable descent time. Then I’ll use Lean to check the argument that extends a finite calculation to an entire residue class.

**20:08:52 · Codex progress update**

The first runs already rule out the notebook’s `10 k` cap as a universal bound. The five-bit start 27 takes 65 shortcut steps to leave its bucket. I’ve also checked a Lean argument that rules out any single constant bound across all widths.

**20:10:11 · Codex progress update**

Lean now checks the rule that lets one endpoint certify a whole residue class. I’m comparing that approach with exact bucket scans and testing which parity prefixes it can settle uniformly.

**20:12:32 · Codex progress update**

Mathematica found an exact first-drop bound for every bucket through 20 bits, and Lean independently checked the sharp bounds through 16 bits. The parity search also certified strict numerical descent for 97.39% of residue classes modulo \(2^{20}\). The uncovered classes are where this proof attempt still needs an argument.

**20:13:43 · Codex progress update**

The parity argument gives an all-width conditional result. For a \(k\)-bit start, let \(s\) count the odd steps among its first \(k-1\) steps. Lean proves that \(3^{s+1}\le 2^{k-1}\) forces the orbit below the bucket by then. This settles many starts and identifies which parity prefixes the criterion leaves unresolved.

**20:14:41 · Codex reply**

I proved a partial descent bound. For a \(k\)-bit starting value, count the odd steps \(s\) among its first \(k-1\) shortcut Collatz steps. **If \(3^{s+1}\le 2^{k-1}\), the orbit drops below its original bit-length bucket within those \(k-1\) steps.** Lean checks this implication for every width. A bound covering every starting value remains open. Lean also checks that the universal bucket-descent statement is equivalent to the Collatz conjecture. [Lean proofs](../../lean/CollatzBucketBounds.lean#L318) · [Equivalence theorem](../../lean/CollatzBucketBounds.lean#L105)

### How the proof attempt works

All inputs in a residue class modulo \(2^r\) have the same first \(r\) parity decisions. If that parity sequence contains \(s\) odd steps, Lean proves the exact identity

\[
T^r(a+2^r q)=T^r(a)+3^s q.
\]

So one calculation at the largest member of a residue class **within a bucket** can certify descent for every smaller member of that class. Each \(k\)-bit bucket also contains each length-\((k-1)\) parity sequence exactly once. The odd-step count therefore has an exact binomial distribution across the bucket, and the fraction covered by the bound above tends to 1 as \(k\) grows. The remaining proof obligation concerns the starts with unusually many odd steps. [Affine and residue-class proofs](../../lean/CollatzDescent.lean#L76) · [Terras’s stopping-time paper](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/30/3/101028/a-stopping-time-problem-on-the-positive-integers)

### What the experiments established

- **Mathematica exhaustively measured the sharp bounds through 20 bits**, covering every start from 2 through 1,048,575. The 20-bit maximum was **199 steps**, attained by **837,799**. The notebook’s `10 k` cap already fails at five bits, where **27 takes 65 steps** to drop below 16. [Mathematica script](../../experiments/CollatzDescentExperiments.wls)
- **Lean independently certified the sharp bounds through 16 bits**, checking both that every start drops within the reported bound and that a witness requires that many steps. [Finite certificates](../../lean/CollatzBucketBounds.lean#L245)
- **The residue search certified strict numerical descent** for **97.39%** of classes modulo \(2^{20}\) within 20 steps. This uses the weaker target \(T^t(n)<n\). One family shows why the horizon has to grow with width: \(2^k-1\) takes \(k\) consecutive odd steps and reaches \(3^k-1\). Even halving at every subsequent step would require a total of at least \(\lfloor\log_2(3^k-1)\rfloor+2\) steps to leave the bucket. [Lean-checked lower-bound argument](../../lean/CollatzBucketBounds.lean#L161)

### 20:15:13 · User

The premise i had but cant formalize myself is that if a logical formulation for N bits can be transformed into a logical formulation for N+1 bits using simple rules than there can not be any surprising behavior for some special number in N+1 bits

**20:15:35 · Codex progress update**

I’ll try to formalize the part of your premise that can carry an induction: what adding a high bit preserves, and when a descent proof for the smaller input transfers to the larger one.

**20:17:34 · Codex reply**

Your intuition gives a real induction rule. **Adding a high bit preserves any strict numerical descent that happens before that bit can affect a parity decision.** I formalized this in Lean. [Descent transfer theorem](../../lean/CollatzDescent.lean#L171)

Take an \(N\)-bit input \(a\) and its lift \(a+2^N\). They take the same first \(N\) parity branches. For \(t\le N\), if \(s_t\) of those first \(t\) steps are odd, their separation is exactly

\[
T^t(a+2^N)-T^t(a)=3^{s_t}2^{N-t}.
\]

If \(T^t(a)<a\), the gap has also shrunk, so \(T^t(a+2^N)<a+2^N\). And if the original drops below **half** its starting value, the lift is guaranteed to lose a bit at that same step. [Exact iterate formula](../../lean/CollatzDescent.lean#L121) · [Bit-loss transfer theorem](../../lean/CollatzDescent.lean#L180)

The distinction matters. Adding the high bit takes \(9\) to \(25\). After two steps, \(9\to14\to7\) loses a bit, while \(25\to38\to19\) is smaller than \(25\) and still has five bits. At time \(N\), the separation is odd, so the **next** parity decisions are necessarily opposite. That’s the exact point at which the smaller orbit stops determining the larger orbit’s branch choices. [Lean-checked example](../../lean/CollatzDescent.lean#L191)

So your premise can carry an induction for **early descent with enough margin**. The remaining cases are the inputs whose descent takes longer than their width. Those need their own argument. For example, \(2^N-1\) increases at every one of its first \(N\) shortcut steps.

### 20:20:07 · User

Is this argument with pursuing? Does a logical formulation provide extra insight that an algebraic or number theoretic approach conceals?

**20:20:29 · Codex progress update**

I’ll check how the high-bit argument relates to the known parity encoding, then assess what the logical representation could add to the search for a descent proof.

**20:21:09 · Codex reply**

Yes. I’d pursue it as a way to **discover a descent invariant**, with the focus on what happens after many steps. The simple rule for adding a bit gives you a clean starting point.

There’s an important piece of context: Terras’s 1976 paper derives exactly the affine high-bit formula we checked in Lean. The number-theoretic argument already explains why the first \(r\) parity decisions depend only on the lowest \(r\) bits. Your Boolean formulation gives you a different way to work with that structure. [Terras, *A stopping time problem on the positive integers*, Theorem 1.2](https://matwbn.icm.edu.pl/ksiazki/aa/aa30/aa3034.pdf#page=2)

**The place I’d look is after the parity history gets longer than the input.** In a \(k\)-bit bucket, every parity sequence of length \(k-1\) occurs exactly once. So a search for forbidden patterns at that length will come up empty. Beyond that point, the starting bits are already fixed, and only some continuations are possible. A Boolean representation lets you ask what those continuations have in common across many residue classes. For instance, a constraint involving a few scattered input bits might capture a family that the residue search handles one class at a time. [Terras, parity encoding](https://matwbn.icm.edu.pl/ksiazki/aa/aa30/aa3034.pdf#page=2)

I’d run one focused test. Take the inputs that still haven’t left their bucket after \(k-1\) steps. Look for the **same rule**, at several widths, that explains why two or more families of survivors eventually descend. Then use the affine formula to try to prove that rule for arbitrary width in Lean.

That’s where logic could earn its keep. It can expose a shared condition among trajectories that look unrelated in a table of numbers. The payoff would be a rule you can reuse at every width, even if it settles only one family of late-descending inputs.

### 20:22:54 · User

Pursue that line of thought. Use your best mathematical thinking. I have faith in you.

**20:23:28 · Codex progress update**

I’ll look for a rule that groups late-descending inputs across widths, then try to prove it for the whole family. I’ll also test where the rule stops applying, since those cases are the ones an induction would still need to handle.

**20:27:24 · Codex progress update**

I found a shared rule in the low bits: certain adjacent starts reach exactly the same value after a block of odd steps. I also found a way to construct late-descending inputs whose full descent can be proved directly. I’m checking both results in Lean and measuring how many hard cases the shared rule covers.

**20:30:51 · Codex reply**

I found a reusable bit rule that reduces some late-descending starts to a smaller bucket. I also proved that **genuine late descents occur at arbitrarily large widths**, even in a family where we can calculate exactly when the drop happens.

### A bit rule that merges two trajectories

Write an odd start as \(n=2^r a-1\), with \(a\) odd, and let \(b=(n-1)/2\). The number \(b\) has one fewer bit. Put \(z=3^{r-1}a\). After \(r\) steps from \(n\) and \(r-1\) steps from \(b\), the two orbits are at \(3z-1\) and \(z-1\).

When \(z\equiv3\pmod4\), both values halve, then take opposite parity branches into **the same value**, \((3z-1)/4\). Lean verifies this for every \(r\) and \(a\) satisfying the rule. It applies to every even-width all-ones input. For example, \(63\) reaches \(182\) in eight steps and \(31\) reaches \(182\) in seven. A strong-induction proof can hand off \(63\) to the already settled smaller start, even though \(182\) is above both. [Lean coalescence proof](../../lean/CollatzCoalescence.lean#L60)

Mathematica found **14,990** twenty-bit starts that had never gone below their own starting value after 19 steps. This rule and a second short merge rule together reduced **5,096** of them to smaller starts within that horizon. The general idea of merging with a smaller trajectory is already used in Collatz verification. The gain here is a single bit condition that explains a family of those merges at every width. [Experiment](../../experiments/CollatzSurvivorExperiments.wls#L58) · [Barina’s verification paper](https://link.springer.com/article/10.1007/s11227-025-07337-0)

### A family with provably late bucket drops

Choose \(j\) as the least integer with \(2^{r+j}>3^r\), and choose \(a\) as the least positive inverse of \(3^r\) modulo \(2^{j+1}\). The start \(2^r a-1\) takes \(r\) odd steps to reach \(3^r a-1\). The inverse condition forces at least \(j+1\) halvings to follow. Its **first** bucket drop is therefore at step \(r+j\) or \(r+j+1\). [Lean run identities](../../lean/CollatzRunDescent.lean#L127)

The key was to compare **three consecutive choices of \(r\)**. In a recurring range of the ratio \(3^r/2^{r+j}\), the inverse residues satisfy an inequality that makes it impossible for all three starts to drop before their respective bit widths. That range recurs infinitely often because \(\log_2(3/2)\) is irrational. Lean checks the modular inequality, and the experiment records the full argument and checks the predicted first drops. One constructed **408-bit** start first dropped at step **410**. [Modular lemma](../../lean/CollatzCoalescence.lean#L107) · [Construction and proof](../../experiments/CollatzSurvivorExperiments.wls#L88)

This is where your logical approach paid off: a shared bit pattern exposed an exact equality between orbits, which gives induction a way to handle some starts long before they descend numerically. The remaining challenge is to find comparable reductions for the survivors outside these families.

### 20:32:38 · User

Do you thing we can get to a proof of Collatz using these techniques?

**20:33:08 · Codex reply**

Possibly. I think we’ve found a useful way to look for a proof, and I can’t yet see how to make it cover every integer.

Coalescence is the part I’d put the most weight on. To prove that \(n\) reaches 1 by strong induction, it’s enough to show that its orbit meets the orbit of **some smaller starting value**. That meeting can happen while both orbits are still high. The Boolean formulation helps us find bit patterns that certify such a meeting for an entire family at once, and Lean checks that the rule holds at arbitrary widths.

The hard step is **proving the rules cover every case**. We’ve shown that increasingly wide inputs can survive increasingly long, and clearing a larger fraction of survivors leaves that obligation intact. The breakthrough would be a rule that takes any unresolved family and either settles it or reduces it to another family that is provably simpler, so the reduction has to end.

I’d test that idea on the odd-width all-ones numbers \(2^{2j+1}-1\). Our Lean result already reduces each even-width all-ones number to the adjacent smaller width. Finding a uniform reduction for the odd widths would settle the whole all-ones family, including inputs with arbitrarily long initial growth. That would be a meaningful sign that the approach can explain the hard cases across widths.

### 20:33:52 · User

Try

**20:33:55 · Codex progress update**

I’ll take on the odd-width all-ones inputs. I’ll look for exact mergers that repeat across widths, then test whether those patterns give a uniform reduction I can prove in Lean.

**20:35:50 · Codex progress update**

The search found an exact pattern: every exponent \(r\equiv31\pmod{64}\) gives a Mersenne start whose orbit joins the orbit of \(2^{r-2}-1\). I’m checking how far that idea extends and which exponent classes still have no such reduction.

**20:39:02 · Codex progress update**

I’ve found 58 exact residue-class reductions so far. There’s also a sharp difference from the even-width case: for odd width \(r\), every smaller start is still strictly below the Mersenne orbit at step \(r+2\). So the immediate merger we used for even widths cannot occur at the same time here. The new reductions work farther along the orbit.

**20:43:22 · Codex reply**

I found exact reductions to smaller all-ones numbers for **58 infinite classes of odd exponents**. I also proved a limit on the simplest version of the strategy. The full odd-width family remains unresolved.

Write \(M_r=2^r-1\). Its first \(r\) shortcut Collatz steps take it to \(3^r-1\). I compared the orbits **after** that initial rise, when their parity patterns can differ. [Lagarias’s Collatz overview](https://www.ams.org/bookstore/pspdf/mbk-78-prev.pdf#page=6)

The cleanest result is that for every \(r\equiv31\pmod{64}\),

\[
T^{r+8}(M_r)=T^{r+6}(M_{r-2})
=\frac{3^{r+2}+125}{256}.
\]

So convergence of the smaller \(M_{r-2}\) implies convergence of \(M_r\) for that entire exponent class. Mathematica found the 58 classes by searching up to 15 steps after the rise. Together they cover **10.2% of odd exponents**, and Lean verified the exact reduction for every class. [Mathematica search](../../experiments/CollatzMersenneExperiments.wls#L20) · [Lean certificates](../../lean/CollatzMersenneMerges.lean#L161)

The limit is just as concrete. **For any fixed horizon \(H\), there are infinitely many odd \(r\) for which \(M_r\) and \(M_{r-2}\) fail to meet at any equal number of post-rise steps through \(H\).** The proof picks exponents for which \(3^{r-1}=1+2^Hq\). At step \(H\) after the rise, the smaller orbit is exactly at \(q\), while the larger one is still strictly above it. An earlier meeting would have forced equality at step \(H\). [Lean obstruction](../../lean/CollatzMersenneMerges.lean#L257)

So the technique does produce induction steps across arbitrarily large widths. The next mathematical challenge is a rule that **chooses a different smaller exponent or compares the two orbits at different post-rise times**. Simply increasing a fixed search depth for \(r\mapsto r-2\) will always leave infinitely many cases.

### 20:46:02 · User

Continue working on this. Try to tighten it up further.

**20:46:11 · Codex progress update**

I’ll test whether comparing the two orbits at different times actually creates new reduction rules. I’ll also look for a way to compress the cases left over, so we can distinguish a stronger argument from a deeper search.

**20:49:17 · Codex progress update**

I found a bound that limits what comparing the orbits at different times can buy us. For sufficiently large exponents, every match within a fixed window after the two peaks must occur at equal times after those peaks. I’m checking that bound in Lean and testing whether smaller ancestors give an independent reduction.

**20:51:32 · Codex progress update**

The reverse search found a new reduction. Every Mersenne exponent congruent to \(13\bmod54\) has a smaller integer that reaches it in six steps. It also exposed a limitation: for any fixed budget of odd steps, an explicit infinite class of exponents has no smaller ancestor within that budget. I’m formalizing both results.

**20:53:53 · Codex progress update**

Lean now checks both bounds and 12 reverse rules. The rules cover about 39% of odd exponent classes as candidates for eliminating a least counterexample. I’m reproducing that count in Wolfram and checking the sharper time bound for orbit merges.

**20:55:40 · Codex progress update**

The reverse search yielded a bound on what deeper searches can add. Weighting each remaining parity prefix gives an upper bound on the total size of all future contracting residue classes. I’m checking the count that goes into that bound.

**20:56:41 · Codex reply**

I tightened the Collatz argument in two directions. Lean now verifies more reductions for odd-width Mersenne numbers, and it also proves limits on two ways of extending those reductions.

**More exponents are covered.** Let \(M_r=2^r-1\). For every \(r\equiv13\pmod{54}\), the smaller integer \((64M_r-73)/81\) reaches \(M_r\) in six shortcut Collatz steps. Lean verifies 12 such residue classes, covering **38.96%** of odd exponents. Combined with the earlier orbit-merge rules, they rule out **45.19%** of odd exponents as candidates for the least Collatz counterexample. [Lean ancestor certificates](../../lean/CollatzMersenneAncestors.lean#L221) · [Earlier merge rules](../../lean/CollatzMersenneMerges.lean#L95)

**Comparing at different times has a limit.** The initial rise takes \(M_r\) to \(3^r-1\). Lean proves that if two Mersenne orbits meet within \(H\) steps of their respective peaks and \(18^H\le 3^r\), where \(r\) is the larger exponent, they must meet at the **same** number of steps after their peaks. An unequal-time merge therefore requires one orbit to run more than \(0.380r\) steps beyond its peak. [Lean rigidity theorem](../../lean/CollatzMersenneRigidity.lean#L188)

**The reverse search also has a limit.** For every \(S\ge1\), Lean proves that the infinitely many exponents \(r\equiv1\pmod{2\cdot3^{S-1}}\) have no smaller ancestor along any path with at most \(S\) odd steps, however many even steps it takes. I also used an exact Wolfram enumeration through depth 14 and a bound on all remaining branches to show that uniform contracting reverse rules of **any length** cover at most **72.13%** of the 3-adic exponent space. That measure bound leaves open whether every ordinary odd exponent eventually has a smaller ancestor. [Lean reverse obstruction](../../lean/CollatzMersenneAncestors.lean#L125) · [Wolfram enumeration and bound](../../experiments/CollatzMersenneTightening.wls#L79)

The logical formulation is paying off here. It turns individual parity patterns into proofs for whole residue classes, and it gives precise limits on how far those proofs extend. The remaining gap is a descent or merge argument for the exponents outside the certified classes.

### 20:58:22 · User

Attack it like a Leibniz!

**20:58:51 · Codex progress update**

I’ll take the Leibniz angle literally and look for a small set of rewrite rules that can carry an induction. I’ll test what those rules can eliminate and look for an invariant that explains the cases they leave behind.

**21:00:20 · Codex progress update**

I found a way to test an entire initial rise at once. The earlier bound ruled out smaller ancestors at the Mersenne number itself. The same congruence appears to rule out smaller orbits joining anywhere along its ascent to \(3^r-1\). I’ll check the argument in Lean.

**21:03:33 · Codex progress update**

Lean has verified the obstruction along the entire ascent. The symbolic search also found a positive rule on another residue class: a smaller start takes ten steps to meet an odd Mersenne after its very first step. I’m checking which exponent classes this search adds.

**21:06:31 · Codex progress update**

The bit-width argument now has a sharp bound. After \(k\) steps, the number of odd branches and the input’s quotient by \(2^k\) give an upper bound that is attained for every feasible odd count. That makes the remaining difficulty precise: controlling how many odd branches an orbit can keep taking.

**21:07:51 · Codex reply**

I turned the bit-width idea into a sharp theorem and used parity words as exact rewrite rules. The rewrites cover new cases, and the same calculus proves where a fixed collection of rules will fall short.

**The bit-width theorem.** Write \(T\) for the shortcut Collatz map, and let \(s\) count the odd branches among the first \(k\) steps. Lean proves
\[
T^k(n)+1\le 3^s\left(\left\lfloor n/2^k\right\rfloor+1\right).
\]
Equality is attainable for every feasible \(s\) and every quotient. In the bucket \(2^k\le n<2^{k+1}\), this gives an exact criterion for *every* start with odd count \(s\) to drop below \(2^k\) in \(k\) steps: \(2\cdot3^s\le2^k\). Adding a bit gives an exact affine rule. Descent still depends on the parity word that follows. [Lean digit theorem](../../lean/CollatzDigitEnvelope.lean#L104)

**The rewrites reach new cases.** For \(M=2^r-1\) with \(r\equiv279\pmod{486}\), the smaller integer \(x=(512M-569)/729\) satisfies \(T^{10}(x)=T(M)\). Wolfram found this and four more classes by equating affine expressions for parity words. Lean verifies all five. Together with the earlier rules, they exclude **46.05% of odd exponents** from containing the least Collatz counterexample. [Lean rewrite certificates](../../lean/CollatzRewriteBarrier.lean#L210) · [Wolfram search](../../experiments/CollatzRewriteExperiments.wls#L26)

**The obstruction now covers the whole ascent.** For every odd-step budget \(S\ge1\), Lean proves that if \(r\equiv1\pmod{2\cdot3^{S-1}}\), no smaller start can join the orbit of \(2^r-1\) anywhere along its initial ascent to \(3^r-1\) using at most \(S\) odd steps. The number of even steps on the joining path is unrestricted. [Lean ascent obstruction](../../lean/CollatzRewriteBarrier.lean#L129)

That sharpens the proof gap. An induction based on joining during the ascent needs rules whose odd-step budget can grow with the exponent. The bit-width recurrence tells us exactly how a parity word acts. The unresolved part is forcing a word that gives progress.

### 21:09:46 · User

Even though our proof is not complete, have we shown anything new that has no equivalent in the literature on Colatz?

**21:09:50 · Codex progress update**

I’ll compare the project’s results with the published Collatz literature, including results stated in terms of stopping times, inverse trees, and verification sieves.

**21:11:58 · Codex progress update**

I found exact precedents for the digit bound and the \(31\bmod64\) merge. I’m checking two closer matches now: whether an earlier inverse-tree census already counted the \(279\bmod486\) class, and whether its ascent argument implies our Lean theorem.

**21:13:52 · Codex reply**

**I haven’t verified a result in the project that has no equivalent in the Collatz literature.** The best candidate is the exact bound on when two Mersenne orbits can meet after their initial rises. Several results I previously called “new” were new to our project. The literature check found closer precedents than I expected.

- **The bit-width bound was already known.** Everett’s 1977 theorem gives the same quotient-and-remainder formula, including the bound on the remainder. Oliveira e Silva states the equivalent bound explicitly and proves it by adding one binary digit at a time. Our contribution here is the Lean formalization and the explicit equality witnesses. [Everett, 1977](https://www.sciencedirect.com/science/article/pii/0001870877900871) · [Oliveira e Silva, 1999, Properties 1–2](https://www.ams.org/mcom/1999-68-225/S0025-5718-99-01031-5/S0025-5718-99-01031-5.pdf)
- **Two of the standout Mersenne examples have exact matches.** Weaver gives the same \(31\bmod64\) merge, with the same parity words and meeting point. I also reproduced Fourier Wren’s published residue census at modulus \(729\). Its one class first reached by joining at the first ascent step is \(M\equiv592\pmod{729}\), exactly our \(r\equiv279\pmod{486}\) example, with the same ten-step joining word. [Weaver, Paper 180, §§2 and 4](https://rstation.ai/problems/collatz/papers/180/v1) · [Fourier Wren, Paper 100, Table 6.1](https://rstation.ai/problems/collatz/papers/100/v1)
- **The ascent obstruction and reverse coverage bound have close precedents.** Weaver uses the same comparison with the orbit anchored at \(1\) to bound incoming paths. Fourier Wren’s inverse-tree estimate implies that uniform contracting reverse rules cover at most **55.17%** of our odd-exponent 3-adic space, improving our **72.13%** upper bound. [Weaver, Paper 180, §§2–3](https://rstation.ai/problems/collatz/papers/180/v1) · [Fourier Wren, Paper 100, Theorem 1.1](https://rstation.ai/problems/collatz/papers/100/v1)

The **best candidate for a modest refinement** is our pairwise theorem. For any two Mersenne exponents, if both orbits meet within \(H\) shortcut steps after their respective initial rises and the larger exponent \(r\) satisfies \(18^H\le3^r\), the two times after the rises must be equal. I found the same modular argument in Weaver’s Mersenne-block paper, under different hypotheses, but did not find this exact pairwise statement with this threshold. I’d describe it as an independently proved quantitative refinement whose priority is unconfirmed. [Our Lean theorem](../../lean/CollatzMersenneRigidity.lean#L188) · [Weaver, Paper 248, Appendix](https://rstation.ai/problems/collatz/papers/248)

So the defensible contribution today is a **machine-checked development of the Mersenne reductions and their limits**, with one specific quantitative result that may be original.

### 21:19:42 · User

Find a forcing word to make progress

**21:19:58 · Codex progress update**

I’ll look for a parity word that gives an exact descent or a merge with a smaller start, then check whether the arithmetic forces that word on any of the remaining odd Mersenne classes.

**21:23:15 · Codex progress update**

A single word pattern explains four of our earlier certificates and extends to every ternary depth. The word gets longer as the depth grows. At each depth, arithmetic forces it on an explicit refinement of the exponent class that defeated our fixed-budget search.

**21:24:52 · Codex reply**

I found a **forcing word that scales with the obstruction**. Let \(O\) and \(E\) denote odd and even shortcut Collatz steps. For every \(S\ge1\), there is an explicit refinement of the exponent class \(r\equiv1\pmod{2\cdot3^{S-1}}\) on which the word
\[
O^K(OE)^S
\]
takes a smaller positive integer into \(M_r=2^r-1\). This gives progress by strong induction. The earlier obstruction excludes paths with at most \(S\) odd steps on that class. This word uses \(S+K\).

**A concrete case.** For every \(r\equiv1783\pmod{13122}\), set
\[
x=\frac{16384M_r-28291}{19683}.
\]
Then \(0<x<M_r\), and \(x\) follows \(O^4(OE)^5\) to \(M_r\) in **14 steps**. At depth \(S=8\), the same construction gives \(O^6(OE)^8\) for \(r\equiv914167\pmod{3188646}\). Lean checked the general word identity and both infinite progressions.

The mechanism is simple. Each \(OE\) pair sends \(1+4a\) to \(1+3a\). So if \(M_r=1+3^S q\), the last \(2S\) steps can start at \(y=1+4^S q\). When \(3^K\mid y+1\), the first \(K\) odd steps can start at
\[
x=2^K\frac{y+1}{3^K}-1.
\]
Choosing \(2^K4^S<3^{S+K}\) ensures \(x<M_r\).

The divisibility condition is forced on **exactly one of the \(3^K\) refinements** of the original exponent class. Writing \(r=2b+1\), it becomes \(4^b\equiv 1-3^S4^{-S}\pmod{3^{S+K}}\). Powers of \(4\) run through all residues congruent to \(1\bmod3\) at that modulus. [Mersenne inverse-word arithmetic](https://rstation.ai/problems/collatz/papers/248)

This reaches arbitrarily deep classes that defeat a fixed odd-step budget. The remaining gap is finding words for the other refinements.

### 21:27:13 · User

Find words for all other refinements. Reach deep into your pattern matching and logical skills. Leave no stone unturned.

**21:27:36 · Codex progress update**

I’ll look for words in the remaining classes and test whether every class can admit a uniform word. I’ll also look for reductions that join an orbit after its initial rise, since those can reach cases the direct ancestor rules miss.

**21:31:09 · Codex progress update**

The first set of refinements has a sharp answer. Of the 81 classes modulo \(13{,}122\), exactly one has a single smaller-start word that works throughout the class at or before the crest. I also found a way to construct a word on a further subrefinement of every one of the 81 classes. I’ll verify that construction for all of them.

**21:35:08 · Codex progress update**

The catalog now has 810 exact certificates, one further progression inside each of the 81 classes at the first depth and each of the 729 at the deeper example. The construction uses a shortest legal inverse prefix, so it also gives a lower bound on how much further each class must be split for a direct ancestor word.

**21:37:01 · Codex reply**

I found **810 certified words**, one on a further arithmetic progression inside every refinement we examined: all 81 classes in the depth-5 example and all 729 in the depth-8 example. I also proved that **80 of the first 81 classes cannot be covered in full by a single fixed word joining at or before the crest**. That explains why the first round of refinements stopped where it did. [Download the 810 certificates](../../experiments/CollatzRefinementCertificates.csv)

For example, the class \(r\equiv3565\pmod{13122}\) gets a word on the finer progression \(r\equiv3565\pmod{118098}\). Writing \(M_r=72658+177147q\), the smaller start is \(53759+131072q\), and
\[
T^{17}(53759+131072q)=M_r.
\]
Its word is \(O^9EOE^2OE^3\). Wolfram replayed all 810 certificates and checked their exponent periods. Lean checked the affine lifting theorem that makes each certificate apply to its whole progression.

The construction also gives the **least further precision needed for a direct contracting word** in each previously unserved class. At precision \(3^J\), I find the shortest legal reverse prefix with \(J\) odd inverses. If its length is \(u\), any continuation with \(K\) more odd inverses takes at least \(K\) more steps. So it cannot contract unless \(2^{u+K}<3^{J+K}\). At the first \(K\) where this holds, I choose the remaining ternary digits to make all \(K\) additional steps odd inverses. That attains the bound.

For the unsplit 81 classes, the exhaustion goes beyond a search cutoff. A fixed word valid on a whole class can use at most nine more odd steps than the original ascent uses, and contraction then permits at most five even steps in the joining word. Checking those possibilities leaves only \(r\equiv1783\pmod{13122}\), even when the word can join partway up the rise.

**Going past the crest gives another way in.** Lean verified that for \(r\equiv1889\pmod{16384}\),
\[
T^{r+16}(M_r)=T^{r+14}(M_{r-2}).
\]
The Chinese remainder theorem places this merge inside **every** odd ternary exponent class on a further dyadic progression. The remaining gap is pointwise coverage. We can now produce an exact smaller-start word inside every refinement, while individual exponents outside the certified progressions still need a reduction.

### 22:01:46 · User

Try to fill the gap some more

**22:02:40 · Codex progress update**

I’ll extend the post-crest search and test the exponents that still escape it. I’ll keep track of which reductions hold on whole residue classes and which ones I can verify only for individual exponents.

**22:06:23 · Codex progress update**

Gap four gives a way into the deep dyadic classes. After the forced prefix, the two crests reduce to the same pair of affine forms at every depth, with just two cases depending on parity. I found a short continuation for each case and am checking that the reductions hold for entire exponent classes.

**22:10:39 · Codex progress update**

The shell proof now gives a concrete merge in every deep dyadic shell, and it survives any compatible ternary refinement. The exact search also found a later gap-two merge for \(r=53{,}747{,}713\), the first nontrivial exponent in the doubly restricted class we were testing. It had escaped the shorter search.

**22:12:25 · Codex reply**

I found a gap-four reduction that reaches **every deep dyadic shell**. For each \(N=v_2(r-1)\ge3\), there’s an explicit progression on which \(M_r=2^r-1\) merges with the smaller \(M_{r-4}\). The Chinese remainder theorem places that progression inside any fixed ternary refinement of the shell. [Lean proof](../../lean/CollatzMersenneShells.lean#L118)

The useful step was to simplify the two orbits after the forced prefix. After \(N+2\) steps past their respective crests, their states have the form \((a+z,\ a+27z)\), with \(z\) odd and \(a\in\{1,2\}\) determined by the parity of \(N\). The dependence on \(N\) is now in \(z\), and the same two short continuations work at every depth.

| Shell | Sufficient residue | Steps after each crest |
|---|---:|---:|
| \(N\) odd | \(z\equiv237\pmod{512}\) | \(N+11\) |
| \(N\) even | \(z\equiv1833\pmod{2048}\) | \(N+13\) |

Counting additional successful continuations gives a certified lower bound of **24.25% in every such shell and ternary refinement**, using at most \(N+256\) steps after each crest. The search counts only branches it has verified. [Exact search](../../experiments/CollatzMersenneShellSearch.py#L48)

The first nontrivial exponent in the doubly restricted class \(r\equiv1\pmod{53{,}747{,}712}\) also has a certificate. Wolfram verified that \(M_{53{,}747{,}713}\) merges with \(M_{53{,}747{,}711}\) after **24,621 steps past each crest**. A separate exact replay verified that all odd Mersenne exponents through \(10{,}001\) reach \(1\). [Reproducible checks](../../experiments/CollatzMersenneShellSearch.py#L84)

The remaining gap is still pointwise. Every deep shell now has explicit reductions, including intersections with the hard ternary classes. A proof still needs to force a reduction for each exponent outside the certified progressions.

### 22:13:43 · User

Are the list of remaining exponents bounded

**22:14:24 · Codex progress update**

I’ll check which bound applies to the finite search and what we can say about exponents outside it.

**22:15:14 · Codex reply**

**The list from the finite scan is bounded. We have no proven upper bound on the odd exponents \(r\) still unresolved by our reductions for \(2^r-1\).**

In fact, the latest forcing-word search for a merger with \(2^{r-4}-1\) leaves arbitrarily large exponents. For any fixed number of steps after normalization, there’s an infinite arithmetic progression of exponents whose two parity sequences match those of a nonnegative and a negative integer. Those reference trajectories stay on opposite sides of zero, so their parity words cannot certify a merger. The positive trajectories can still merge later.

For a fixed gap of four, a published preprint bounds the number of exceptions below \(J\) by \(O(J/\sqrt{\log J})\). Their fraction tends to zero. Whether there is a **last** exception remains open. [Weaver, §8](https://rstation.ai/problems/collatz/papers/21)

### 22:17:36 · User

What do you recommend? Can we make progress using this technique? Will there always be larger exponents that leave the conjecture undecided?

**22:17:37 · Codex progress update**

I’ll test whether changing the comparison exponent can bypass the obstruction and give us a stronger induction step.

**22:19:37 · Codex progress update**

Changing the gap helped in an exact search. I found a merger at gap six in a class that gaps two and four missed, and I’m checking whether the same certificate covers the entire class.

**22:20:41 · Codex reply**

**Yes, this technique can make progress. I’d make the search depth and the comparison exponent depend on the residue class.** A fixed search depth will always leave arbitrarily large exponents unresolved, even if we try every smaller Mersenne number. Whether an adaptive rule can cover every exponent is open.

**Changing the gap already helped.** For every \(r\equiv32767\pmod{65536}\), the orbits of \(2^r-1\) and \(2^{r-6}-1\) merge exactly 18 shortcut steps after their respective initial odd runs. At \(r=32767\), gaps two and four both missed within 256 steps. Wolfram verified the gap-six certificate, and Lean checked that it extends to the entire residue class. [Lean certificate rule](../../lean/CollatzMersenneMerges.lean#L67)

The reason to vary the depth is structural. Write \(N=v_2(r+1)\). After the initial odd run, the larger orbit takes two steps and then \(N\) forced halvings. On the subsequence \(r=2^N-1\), I can rule out a merger with **any** smaller Mersenne number while both orbits are within \(N+2\) steps of their respective peaks, for \(N\ge5\). The proof uses rational reference orbits with the same parity prefixes and disjoint trajectories, together with the existing affine rigidity lemma. The gap-six certificate succeeds at the very first step beyond that obstruction. [Lean rigidity lemma](../../lean/CollatzMersenneRigidity.lean#L175)

I’d organize the next search around **the first odd value after those forced halvings**. Split by its residue and look for a shared future with a smaller positive start, including non-Mersenne starts. The proof milestone is a rule that guarantees such a reduction on every branch. Each new infinite class is genuine progress toward that milestone.

### 22:24:46 · User

okay continue. this is exciting. i hope you are enjoying it too.

**22:24:48 · Codex progress update**

I am. The gap-six merger gives us something concrete to build on. I’ll test what happens at the first odd value after the forced halvings and formalize the reductions that hold for entire exponent classes.

**22:27:21 · Codex progress update**

The first-step rule now covers several entire exponent classes. I also found a constraint on using a smaller, non-Mersenne start: to join soon after the halvings, its orbit must already have taken nearly as many odd steps as the Mersenne orbit. I’ll check that bound in Lean.

**22:30:41 · Codex progress update**

Wolfram checked 292 exact mergers across 60 whole exponent classes. I also found smaller residue classes in two shells where the first-step rule found nothing. Each of those needed a longer suffix.

**22:34:21 · Codex reply**

The adaptive search found a rule that reduces **60 entire exponent classes**. Each class contains infinitely many exponents. The deepest one is \(v_2(r+1)=2995\), where gap \(1514\) gives a merger with \(2^{r-1514}-1\). Wolfram verified all 292 gap certificates found for \(v_2(r+1)\le3000\), and Lean checked the whole-class reductions at depths 11 and 15. [Wolfram experiment](../../experiments/CollatzMersenneShadowExperiments.wls#L32) · [Lean certificates](../../lean/CollatzMersenneMerges.lean#L171)

The rule is simple once the gap is chosen. Write \(N=v_2(r+1)\) and let \(Q\) be the first odd value after the \(N\) forced halvings. If the rational reference \(3^{-d-1}-1\) reaches \(1\) in \(N+2\) steps with exactly \(d+2\) odd steps, then the two actual trajectories arrive at \(Q\) and \(1+3Q\). Both go to \((3Q+1)/2\) on the next step. A single reference word therefore proves the merger for every exponent in that class. [Lean normalization](../../lean/CollatzMersenneObstacle.lean#L366)

Longer words reached classes where the first-step rule found nothing. For \(N=54\), 12 extra steps certified **3 of 2,048** odd residues of \(Q\). For \(N=92\), 11 extra steps certified **3 of 1,024**. These are exact reductions, and the uncovered residues give us specific cases to work on. [Residue search](../../experiments/CollatzMersenneShadowSearch.py#L32)

Lean also verified a constraint on using arbitrary smaller starts. To meet the Mersenne orbit \(t\) steps after its peak, a smaller start must already have taken **more than \(r-2t\) odd steps in excess of even steps**. That explains why a short reverse search is so limited. The main gap remains a rule that guarantees a merger for every remaining residue. [Lean bound](../../lean/CollatzMersenneObstacle.lean#L315)

### 22:36:39 · User

Find a rule that guarantees a merger for every remaining residue

**22:36:41 · Codex progress update**

I’ll look for a rule that covers the whole residue space. I’ll start by checking whether the same obstruction can defeat every fixed-depth rule at once, then look for a way around it.

**22:40:14 · Codex progress update**

I found a residue that defeats every fixed-depth Mersenne comparison in both shells we were studying. It also suggests an escape: follow the long odd run until it ends, then apply a merger word to the new pair of values.

**22:46:05 · Codex reply**

I found a merger rule that reaches arbitrarily deep refinements of one hard class. I haven’t found a rule that guarantees a merger for every remaining residue.

**A fixed-depth table cannot cover the remaining cases.** In both \(v_2(r+1)=54\) and \(92\), the normalized odd value \(Q\) can be congruent to \(-1\) modulo arbitrarily high powers of two. That forces an arbitrarily long odd run. During it, every smaller Mersenne candidate has already exceeded its allowance of even steps. For every fixed cutoff, there are arbitrarily large exponents for which no smaller Mersenne orbit merges within that cutoff on both clocks. Wolfram checked the candidate gaps, and Lean verified the argument that turns those counts into a merger obstruction. [Exact search](../../experiments/CollatzMersenneShadowSearch.py#L78) · [Lean obstruction](../../lean/CollatzMersenneRigidity.lean#L201)

**Waiting for that odd run to end gives a new rule.** In the \(v_2(r+1)=54\) class, write \(Q+1=2^L P\) with \(P\) odd. Lean proves that if \(L\ge11\) and
\[
3^{L-4}P\equiv14395\pmod{16384},
\]
then \(2^r-1\) merges with \(2^{r-16}-1\) after \(L+70\) steps past their respective peaks. This certifies one infinite progression for **every** \(L\ge11\). [Lean merger theorem](../../lean/CollatzMersenneSecondary.lean#L82)

That leaves a sharper problem. Once we strip the forced odd run, can we choose a smaller comparison that works for **every** resulting odd cofactor \(P\)? The new rule covers one residue class of \(P\) at each depth. The other classes remain open.

### 22:48:47 · User

How many classes remain open? What are the characteristics of these classes that make them challenging to our approach?

**22:48:58 · Codex progress update**

I’ll count the classes at the modulus used by the new rule and check what the uncovered classes have in common.

**22:50:15 · Codex progress update**

Checking every 14-step word changed the count. I found six successful cofactor residues where we had one. I also found a finite check that rules out other comparison gaps at sufficiently deep refinements.

**22:52:01 · Codex reply**

**In the \(N=54\) class, 8,186 of the 8,192 cofactor residues remain unresolved at the 14-step cutoff.** The previous rule covered one residue. An exhaustive check found five more, and Lean now verifies all six. [Lean certificates](../../lean/CollatzMersenneSecondary.lean#L82)

Write \(N=v_2(r+1)\) and \(Q+1=2^L P\), with \(P\) odd. At each fixed \(L\), the table counts the odd residues of \(P\) modulo \(2^{14}\). It considers **every smaller Mersenne comparison** up to \(N+2+L+14\) steps after each orbit’s peak, for \(r\) at least three times that cutoff. [Exact search](../../experiments/CollatzMersenneShadowSearch.py#L139) · [Lean clock bound](../../lean/CollatzMersenneRigidity.lean#L201)

| Class | Merger certified | Unresolved at cutoff |
|---|---:|---:|
| \(N=54,\ L\ge88\) | 6 | 8,186 |
| \(N=92,\ L\ge118\) | 0 | 8,192 |

**The main difficulty is balancing the odd steps.** During the long odd run, the larger orbit takes no even steps. A smaller Mersenne orbit needs extra odd steps to make up for its lower peak, so many candidate gaps have already exhausted their allowance of even steps before that run ends. In the deep \(N=54\) classes, **7,404 residues** never balance the odd counts within the remaining 14 steps. Another **782** balance the counts while retaining different affine offsets. In the deep \(N=92\) classes, the surviving comparisons need to make up 14 odd steps in 14 moves, and both orbits spend the first move halving. [Exact search](../../experiments/CollatzMersenneShadowSearch.py#L139)

These are counts for a specified deadline. The total still unresolved with longer trajectories or smaller non-Mersenne comparisons is unknown.

### 23:00:04 · User

Have we exhausted this approach

**23:00:19 · Codex progress update**

I’ll check whether the last obstruction was specific to the 14-step cutoff or applies to any fixed cutoff after the second normalization.

**23:02:04 · Codex reply**

**We’ve exhausted fixed-length Mersenne merger searches as a route to complete coverage. The broader parity-word approach still has room.**

The obstruction goes beyond the 14-step experiment. For **any fixed number \(K\)** of extra steps after the second normalization, both the \(N=54\) and \(N=92\) shells contain arbitrarily large exponents that evade every smaller Mersenne comparison within that budget. Choosing the gap adaptively still leaves these cases. The proof uses an exact check of the odd-step deficits and Lean’s result that a sufficiently early merger must balance those counts. [Exact check](../../experiments/CollatzMersenneShadowSearch.py#L78) · [Lean rigidity lemma](../../lean/CollatzMersenneRigidity.lean#L201)

This sharpens your bit-refinement idea. Each extra bit correctly predicts another piece of the trajectory. Yet for every finite lookahead, some residue classes can shadow an obstructing rational trajectory throughout that window.

Parity words still give exact reductions for infinite classes. I’d use them as steps in an **adaptive proof** that skips entire forced runs and shows progress across successive normalizations. The missing ingredient is a quantity that provably decreases on every unresolved branch. A larger fixed table cannot supply that guarantee.

### 23:04:35 · User

Continue exploring parity words

**23:04:45 · Codex progress update**

I’ll follow the parity words through the next forced halving run and look for a reusable merger rule that works beyond the last fixed cutoff.

**23:07:50 · Codex progress update**

I found a constructive rule for the affine pairs. Given any fixed parity prefix, it chooses a finite extension that makes the two trajectories merge. That gives us a way to build a successful subprogression inside a stubborn residue class without an exhaustive search.

**23:09:39 · Codex reply**

**Every finite parity prefix in the two hard shells has a refinement that guarantees a merger.** I found a deterministic way to construct that refinement. In the \(N=54\) and \(N=92\) shells, it produces an entire exponent progression that merges with the orbit at exponent \(r-16\) or \(r-46\), respectively. [Word generator](../../experiments/CollatzParityWords.py#L22) · [Mersenne search](../../experiments/CollatzMersenneShadowSearch.py#L184)

The rule tracks the pair as \(x,\ 3^d x+a\). While \(d>0\), it chooses bits that keep the second orbit even. An even offset halves, and an odd offset lets the first orbit take an odd step and reduce \(d\) by one. A common odd step handles zero offset. Once \(d=0\), short words shrink \(|a|\) until the trajectories coincide. Each choice fixes one more bit of the input residue.

For one \(N=54\) example, I kept **40 prescribed bits** that make one trajectory shadow the fixed point \(-1\). The generator found a **124-step word** in that class. Lean verified the affine certificate, and Wolfram checked that it gives a merger with \(2^{r-16}-1\) at 364 steps past the respective peaks. [Lean certificate](../../lean/CollatzParityWords.lean#L21)

This gives us a precise distinction. **Every finite prefix can be extended to a successful word.** A particular exponent already has its remaining bits fixed. The open step is to prove that those fixed continuations eventually enter a merger class.

### 23:12:44 · User

What is the smallest number that escapes our classification

**23:12:49 · Codex progress update**

I’ll check the recorded certificates so I can distinguish the first input our rules miss from the first input we haven’t verified by running its orbit.

**23:15:04 · Codex reply**

**127 is the first gap in our recorded rules for odd Mersenne starts.** The earlier cases are covered: \(7\) drops to \(5\) in seven shortcut steps, and \(31\) has the smaller ancestor \(27\), which reaches it in three. [Descent rule for 7](../../lean/CollatzDescent.lean#L249) · [Ancestor rule for 31](../../lean/CollatzOddMersenneBasics.lean#L114)

I checked the missing case in Lean. Its 15-step parity word gives
\[
T^{15}(127+2^{15}q)=77+3^9q<127+2^{15}q
\]
for every \(q\ge0\). So the same word certifies descent for the entire residue class, and \(127\) itself reaches \(1\) in 31 shortcut steps. [Parity lifting theorem](../../lean/CollatzDescent.lean#L209)

If you count **only equal-time mergers measured from each orbit’s own peak**, the first miss is **7**. It reaches the \(1\leftrightarrow2\) cycle out of phase with both smaller Mersenne starts.

### 23:17:08 · User

What remaining techniques can prove that those fixed continuations eventually enter a merger class.

**23:17:32 · Codex progress update**

I’ll look at what could turn a word that works on some lifts into a guarantee for a fixed exponent. I’ll check which arithmetic bounds apply to the branches we’ve found and where they still fall short.

**23:19:54 · Codex progress update**

I found a useful test for a proof by descent. Two exact parity blocks return to the same affine pair and shrink its positive base. Another block returns to that same pair and grows the base. So a proof needs to control how those blocks can follow one another.

**23:21:18 · Codex reply**

**I’d try to prove descent across blocks of parity steps on the actual positive integers.** The word generator can choose a successful continuation. A proof for a fixed exponent has to account for the continuation its bits actually select.

I tested this on the pair \((x,9x+1)\) that appears after normalization. Lean verifies two parity blocks that return to the same pair form with a **smaller** base. It also verifies an 11-step block that returns to the same form with a **larger** base, taking \(767+2048q\) to \(820+2187q\). The pair state alone therefore gives no decreasing rank. The next lemma to prove is that expanding returns must eventually be offset by enough contraction, or that they expose a different merger. [Lean return certificates](../../lean/CollatzParityWords.lean#L55)

Two techniques can help close that gap:

- **Bound how long a fixed exponent can follow a rational reference.** With \(H=v_2(r+1)+2\), the forced odd-run length \(L\) satisfies \(H+L=v_2(3^{r+1}+2^H-1)\). Applying Yu’s bounds for 2-adic linear forms gives \(L=O_H(\log r)\) and, by the same calculation at the next normalization, a halving-run length \(J=O_H((\log r)^2)\). That controls those specific delays. A surviving trajectory can still switch between different blocks. [Yu’s theorem](https://doi.org/10.1515/FORUM.2007.009) · [Explicit bound, Theorem 5.4](https://msp.org/ant/2025/19-4/ant-v19-n4-p02-s.pdf#page=19)
- **Allow a different smaller start and different clocks.** Under strong induction on positive integers, any exact meeting with a smaller start is enough. This gives us another exit when the designated Mersenne partner falls out of phase or its odd-step deficit grows. [Lean common-future theorem](../../lean/CollatzCoalescence.lean#L95)

The concrete gap is now **a bound on sequences of expanding returns along actual exponents**. We can already certify individual long continuations: the least exponent in the deep \(N=54,\ L\ge88\) class missed the 14-step table, and exact modular replay found its merger with the exponent-\(r-16\) orbit **6,220 steps past their peaks**. The remaining proof has to explain why every such replay eventually succeeds or finds a different smaller start.

### 23:26:31 · User

Have we formalized any new mathematical idea with respect to collatz like problems

**23:26:39 · Codex progress update**

I’ll check what Lean actually proves in the project and compare the strongest results with the nearby Collatz literature.

**23:30:17 · Codex reply**

**Yes. The strongest result we’ve formalized turns a single observed merger into a proof for an infinite family.**

Take two Mersenne starts \(2^r-1\) and \(2^m-1\), with \(m<r\). If their trajectories meet within \(h\) steps of their respective peaks and \(r\ge2h\), Lean proves that the meeting must occur at the **same post-peak step** and with the **same total odd-step count**. Those facts make the merger lift automatically to infinitely many common shifts of the two exponents. In other words, the numerical coincidence itself supplies the conditions needed for a uniform parity-word certificate. [Lean rigidity theorem](../../lean/CollatzMersenneRigidity.lean#L164) · [Lean lifting theorem](../../lean/CollatzMersenneRigidity.lean#L228)

In this check, I tightened our earlier \(r\ge3h\) bound to \(r\ge2h\) and proved the underlying scale-and-offset lemma for **any odd multiplier greater than one**. The algebra therefore applies to other Collatz-like maps with the same affine structure. The trajectory theorem in Lean is for the standard shortcut map. [General algebraic lemma](../../lean/CollatzMersenneRigidity.lean#L145)

**The distinction in the literature is the scope of the theorem.** Weaver’s work already uses the same modular separation argument for structured blocks of Mersenne starts. I didn’t find the same arbitrary-pair theorem with the twice-horizon bound in the sources I checked. I’d describe our contribution as a sharper pairwise theorem and a machine-checked lifting result. Publication priority remains unestablished, and the theorem leaves open whether every starting value eventually produces such a merger. [Weaver, Appendix](https://rstation.ai/problems/collatz/papers/248)

### 23:32:00 · User

How do you propose moving towards a stronger result

**23:32:49 · Codex progress update**

I’ll test whether the merger theorem can cover longer trajectories, then separate that from the stronger goal of proving that every exponent finds a merger.

**23:36:23 · Codex progress update**

Lean now verifies the longer merger window. It also checks a new infinite exponent class whose first merger is outside the old 14-step search. The next proof target is to cover a whole exponent subfamily with these reductions.

**23:37:10 · Codex reply**

**I’d aim to prove that every exponent in one hard subfamily either merges with a smaller Mersenne start or descends below its own start.** The first target I’d choose is \(v_2(r+1)=54\) with \(v_2(Q+1)=11\), where \(Q=(3^{r+1}-1)/2^{56}\).

We now have a foothold there. Lean certifies an infinite progression, with period \(2^{253}\), whose orbits merge with the exponent-\(r-16\) orbits **255 steps past their peaks**. That progression escapes the earlier 14-step search. I also tightened the rigidity theorem from \(r\ge2h\) to \(3^r>4^h\), which extends the certified merger window from half the exponent to about **79%** of it. [Lean progression](../../lean/CollatzMersenneSecondary.lean#L150) · [Lean rigidity theorem](../../lean/CollatzMersenneRigidity.lean#L209)

For the whole subfamily, I’d group parity words into **return blocks**. Each unresolved branch would need to merge, descend, or return to the same admissible family with a smaller positive integer parameter. That last condition gives a strong-induction proof even when different inputs require different numbers of steps.

The hard case is a sequence of expanding returns. We already have examples of individual returns that grow, so the next lemma I’d try to prove is that **the arithmetic of the actual exponent forces a contraction or another merger partner after a sequence of expanding returns**. A proof of that lemma would move us from certifying individual progressions to covering a whole subfamily.

### 23:52:54 · User

Go ahead and

**23:53:29 · Codex progress update**

I’ll start with the expanding return block we already know. I’ll check whether an exponent can repeat it for arbitrarily long and whether a different smaller Mersenne comparison can give those continuations an exit.

**23:58:42 · Codex progress update**

Lean now checks exactly how long the eleven-step block can repeat, and a five-step exit that works after any number of repeats. The rational-reference audit also found why a universal cutoff fails here, even if we switch to other smaller Mersenne partners.

## December 4, 2026

**00:01:39 · Codex reply**

I proved an exact exit rule for the expanding branch in the \(N=54,\ L=11,\ J=15\) subfamily.

After normalization, the pair is \((x,9x+1)\). The eleven-step expanding block can repeat at least \(k\) times **exactly when**
\[
2^{11k}\mid 139x+1931.
\]
So every positive integer eventually leaves this particular block. If the base at departure is \(23\bmod32\), a five-step word merges the pair. Lean verifies the resulting merger with the exponent-\(r-16\) orbit after \(87+11k\) steps past their peaks. The search constructs an infinite exponent progression for every \(k\), and I checked examples through \(k=100\). [Lean repetition bound](../../lean/CollatzParityWords.lean#L143) · [Lean merger theorem](../../lean/CollatzMersenneSecondary.lean#L191)

I also found a limit on switching partners. At the rational reference that repeats the expanding block forever, **every smaller Mersenne gap is excluded**. Wolfram confirmed the finite check for gaps \(1\) through \(44\), and a size bound handles all larger gaps. Together with the rigidity theorem, this gives positive exponents in the same subfamily that evade **every** smaller Mersenne comparison within any prescribed cutoff. [Exact reference audit](../../experiments/CollatzMersenneShadowSearch.py#L265)

The subfamily remains open. We can prove that one expanding block ends and certify a merger for a specific exit. The missing step is to control what happens at the other exits, where the trajectory can switch to a different expanding block.

### 00:12:10 · User

Any path forward

**00:12:39 · Codex progress update**

I’ll test whether a non-Mersenne comparison can give an exit on the same exponent residues that defeat the bounded Mersenne search.

**00:13:14 · Codex progress update**

I’ll test the binary and ternary rules together on one hard branch. That should show exactly where smaller non-Mersenne starts help and what cases still evade both searches.

**00:17:02 · Codex progress update**

I found a useful change of comparison. Both growing return blocks align with a different pair whose positive base is about one quarter as large. I’m checking the rule for an arbitrary run of odd steps, so it can apply beyond those two examples.

**00:19:36 · Codex reply**

Yes. **Change the comparison pair when the forward return grows.** Lean now proves that, on both known expanding blocks, the pair
\[
(W,9W+1)
\]
has a common future exactly when the smaller pair
\[
(z,9z+8),\qquad z=\frac{W-3}{4},
\]
does. The largest entry drops to about one quarter of its former value. That gives us a genuine decreasing step even where the original forward return expands. [Lean rewrite](../../lean/CollatzParityWords.lean#L242) · [Common-future equivalence](../../lean/CollatzParityWords.lean#L331)

I also found a reason to allow **different arrival times**. The test value \(W=468{,}685{,}567\) satisfies the binary and ternary congruences we retained from the hard shell, yet Lean proves its two trajectories reach opposite phases of the \(1\leftrightarrow2\) cycle and never meet on equal clocks. This witness satisfies those congruences alone. It says nothing about whether it arises from an actual Mersenne exponent. [Lean phase obstruction](../../lean/CollatzParityWords.lean#L373)

The next target is to **close the decreasing rewrites on the compressed states that actually come from Mersenne exponents**. For each such state, we need a common future or another strictly smaller comparison. We have the first decreasing rewrite. Proving that the resulting family admits the next one is the gap.

### 00:20:24 · User

Continue

**00:20:46 · Codex progress update**

I’ll look for a second decreasing comparison for the compressed pair. I’ll keep the ternary congruence that comes from the Mersenne exponent, since dropping it admitted pairs that never meet on equal clocks.

**00:23:02 · Codex progress update**

The ternary congruence gives a second shrinking comparison. It also shows why that move cannot repeat indefinitely: the new lower entry is divisible by three, so every earlier point on a trajectory to it is larger.

**00:25:50 · Codex progress update**

The first scan found a pattern worth proving. Every merger it found on an entire residue class used the same two-step clock offset. I’ll check whether that offset is forced by the affine formulas.

**00:29:50 · Codex progress update**

Two refinements now have certified smaller ancestors on both sides. The Wolfram audit confirms that neither refinement has an equal-clock merger within the old search horizon, so the new comparisons reach cases the earlier exit rule missed.

**00:32:03 · Codex reply**

I found a smaller comparison on two infinite families of Mersenne exponents in the difficult \(54,11,15\) shell. For those families, Lean proves that asking whether \(W\) and \(9W+1\) share a future is equivalent to asking the same question of **two starts both below \(W\)**. Wolfram verified that these refinements have no equal-clock merger through the previous 16- and 17-step search horizons, respectively. [Lean reduction](../../lean/CollatzParityWords.lean#L441), [Wolfram audit](../../experiments/CollatzMersenneTightening.wls#L156)

I also proved two limits on how far the current moves can take us.

- **Reversing the parity words eventually stalls.** On both expanding branches, the ternary constraint gives a second compression to \((u,9u+11)\), where \(u=(2W-11)/9\). Lean proves \(u\equiv9\pmod{27}\). Every ancestor of \(u\) is therefore \(2^j u\), so reversing more steps cannot shrink that coordinate. [Shell comparison](../../lean/CollatzMersenneSecondary.lean#L275), [ancestor theorem](../../lean/CollatzParityWords.lean#L331)
- **Independent clocks have a rigid limit.** If \(T^t(z)=T^s(4z+3)\) holds with fixed clocks on an entire arithmetic progression, Lean proves \(s=t+2\). The existing phase witness therefore blocks every fixed-clock identity on any progression containing it. That witness belongs to the congruence model, and its realization by an actual Mersenne exponent remains open. [Clock theorem](../../lean/CollatzParityWords.lean#L453), [phase obstruction](../../lean/CollatzParityWords.lean#L517)

The next proof target is to make the smaller comparisons **closed under reduction**. The size drops are now rigorous on these families, but the resulting pairs need a rule of their own. If they can be brought back into a family governed by the same decreasing comparison, the size drop can drive an induction.

### 00:37:33 · User

Try to get to that induction

**00:37:35 · Codex progress update**

I’ll use the smaller pairs as the induction targets and check which reductions return to the same family. That should give us a precise statement of what the induction still needs.

**00:40:59 · Codex progress update**

I found a return that closes on the same pair shape: six steps send \((x,9x+1)\) to the swapped pair based at \((9x+1)/64\). A single congruence controls how many times that smaller comparison repeats before a merger.

**00:46:00 · Codex reply**

I got the induction to close on explicit infinite subfamilies of **both** expanding branches in the \(54,11,15\) shell.

The key is a six-step return. If \(x\equiv7\pmod{64}\), the pair \((x,9x+1)\) becomes \((9y+1,y)\), where \(y=(9x+1)/64<x\). This gives the same comparison at a strictly smaller base, with the coordinates swapped. The quantity that counts the remaining returns is
\[
55y-1=\frac{9}{64}(55x-1).
\]
So if \(v_2(55x-1)=6k+4\), each return subtracts six from the valuation. After exactly \(k\) returns, the base is \(23\bmod32\), where the five-step merger applies. Lean proves that the **first merger is at step \(6k+5\)**. [Lean induction](../../lean/CollatzParityWords.lean#L277)

A seven-step contraction brings refinements of both original expanding branches into this induction. For every \(k\ge0\), each branch has a full arithmetic progression of Mersenne exponents realizing that depth. Wolfram checked 66 such progressions through \(k=32\), including a first merger at step 216 after normalization. [Shell theorem](../../lean/CollatzMersenneSecondary.lean#L292) · [Wolfram audit](../../experiments/CollatzMersenneTightening.wls#L185)

The remaining gap is coverage. These subfamilies now have a decreasing rule and a proved base case. The other residues still need a route to a merger or to a smaller comparison in a covered family.

### 00:48:17 · User

Attack the other residues until they give up their secrets

**00:48:19 · Codex progress update**

I’ll start where the last induction stops and trace those residues until they merge, return to a smaller pair, or expose a new obstruction.

**00:50:49 · Codex progress update**

The offset-two branch has its own induction. At \(59\bmod128\) the pair merges, while its sibling \(123\bmod128\) returns to a strictly smaller offset-two pair. A second sibling pair follows the same pattern. I’ll check both and trace them back to the original exponent classes.

**00:56:48 · Codex progress update**

Both new inductions are now running on refinements of the original Mersenne exponent classes. Wolfram checked 132 progressions, including one whose first merger is at step 282 after normalization. The broader residue scan also shows where the current rules still stop.

**00:57:43 · Codex reply**

I found two closed inductions in the previously unresolved **offset-two branch** \((D,9D+2)\). In both, one residue merges and its sibling returns to the same pair shape at a strictly smaller base.

| Steps | Merger residue | Shrinking return |
|---|---|---|
| 7 | \(D\equiv59\pmod{128}\) | \(D\equiv123\pmod{128}\) gives \(D'=(27D+7)/128\) |
| 8 | \(D\equiv219\pmod{256}\) | \(D\equiv91\pmod{256}\) gives \(D'=(81D+53)/256\) |

The mechanism is a parity split at the pair \((b,3b+1)\). If \(b\) is odd, the next step merges the pair. If \(b\) is even, it produces \((b/2,9(b/2)+2)\). The valuations of \(101D-7\) and \(175D-53\) count how many shrinking returns occur before the respective merger. Lean checks both inductions and their application to the original Mersenne trajectories. Wolfram verified **132 exponent progressions**, including a first merger at step **282** after normalization. [Lean proofs](../../lean/CollatzParityWords.lean#L535) · [Shell theorem](../../lean/CollatzMersenneSecondary.lean#L355) · [Wolfram audit](../../experiments/CollatzMersenneTightening.wls#L219)

There’s also a uniform reduction for longer odd runs. When an odd run of length at least seven produces an odd offset-two base \(D\), the ternary divisibility supplies two starts **both below \(D\)** with the same respective futures as \(D\) and \(9D+2\). This gives a smaller comparison even when neither induction applies. [Lean reduction](../../lean/CollatzParityWords.lean#L952)

The 16-step scan of all **32,768 odd offset-two residue classes** found **2,996 mergers** and **3,622 returns to smaller offset-one or offset-two pairs**. The other **26,150** remain unclassified by those rules at that depth. [Residue census](../../experiments/CollatzMersenneTightening.wls#L236)

### 01:06:57 · User

I appreciate what you’re trying to do in classifying these residues but it feels like we are chipping away at an infinite block of ice. Each time we establish a new result there are additional results that escape our analysis.

My original intuition is that for any number of bits N we have a logical machine that transforms those bits. Further, there are simply rules for going from a machine of size N to arbitrarily large machines of size N+k. There must be a way to demonstrate that these particular transformations can never result in a machine that transforms a bit pattern to larger bit patterns indefinitely.

**01:07:04 · Codex progress update**

I’ll shift from residue coverage to the machine itself. I’ll look at what appending a bit preserves, then identify what a proof would need to say about repeated growth from a finite input.

**01:13:31 · Codex progress update**

The width recurrence gives a stronger result than I expected. Every finite parity continuation is still available, but the entire machine has a provably sparse set of outputs when you group widths in blocks of five. I’ll check that bound in Lean.

**01:17:13 · Codex reply**

Your \(N\to N+k\) idea does yield a theorem about the **whole machine**. I proved in Lean that if you run the shortcut Collatz map for \(5m\) steps on all \(32^m\) inputs of width at most \(5m\), there are at most **\(27^m+29^m\) distinct outputs**. The proof uses the one-bit extension rule and works at every width in that family. [Lean proof](../../lean/CollatzWidthGrowth.lean#L137)

The key is to count the outputs collectively. Give an input with \(s\) odd steps in \(w\) clocks the weight \(2^{w-s}3^s\). Its two one-bit extensions share those \(w\) parities and have opposite next parities. Their weights are therefore twice and three times the old weight. The total weight is exactly \(5^w\). At width \(5m\), inputs with at most \(3m\) odd steps land below \(27^m\), and the weight count limits the other inputs to \(29^m\). [Weight identity](../../lean/CollatzWidthGrowth.lean#L75)

**That constrains a single orbit.** If it never repeats, advancing each of its visits below \(32^m\) by the same \(5m\) steps gives distinct outputs. So it can make at most \(27^m+29^m\) such visits. Summing over width buckets shows that the reciprocals of the visited values are summable. Consequently, the cumulative effect of the \(+1\) terms is bounded, and an unbounded orbit would have to satisfy
\[
\frac{3^{s_t}}{2^t}\longrightarrow\infty,
\]
where \(s_t\) counts its odd steps through time \(t\). The width argument gives a direct route to a sparsity phenomenon also established by García and Tal. [Lean orbit bound](../../lean/CollatzWidthGrowth.lean#L176) · [García and Tal](https://matwbn.icm.edu.pl/ksiazki/aa/aa90/aa9033.pdf)

That leaves a precise target for your induction. **For every fixed finite input, show that \(3^{s_t}/2^t\) stays bounded along some infinite subsequence.** Every finite parity word is realizable when the high bits can be chosen freely. A fixed positive integer has only finitely many \(1\)-bits to supply. Lean now identifies that eventual zero padding by an exact test on the normalized output. The missing step is to turn that constraint into a bound on the odd-step surplus. [Parity realization](../../lean/CollatzDescent.lean#L165) · [Zero-padding theorem](../../lean/CollatzDigitEnvelope.lean#L276)

### 05:05:47 · User

Can you establish such a bound

**05:05:51 · Codex progress update**

I’ll try to turn the zero-padding condition into a bound on the odd-step surplus. I’ll also look for a simpler criterion that captures exactly what the bound requires.

**05:10:26 · Codex progress update**

The universal bound would rule out every divergent Collatz orbit. I found a narrower result the bit machine can prove: an orbit with sufficiently few distinct parity blocks must repeat a state, which forces its multiplier to tend to zero.

**05:13:32 · Codex reply**

I couldn’t establish the bound for every positive integer. The width argument shows that \(R_t=3^{s_t}/2^t\) has only two possible limits. On a bounded orbit it tends to \(0\), because the orbit eventually cycles and each lap has multiplier strictly below \(1\). On an unbounded orbit it tends to \(+\infty\), because the cumulative correction from the \(+1\) terms is bounded. So a finite bound along any infinite subsequence would rule out divergence. [Lean cycle bound](../../lean/CollatzWidthGrowth.lean#L342)

I did establish two conditions that force \(R_t\to0\).

- **A polynomial upper bound suffices.** If \(R_t=O(t^{1.02})\), the orbit must eventually cycle. On a nonrepeating orbit the bounded correction would give the same growth bound for the actual values. But the width theorem allows only \(O(X^{0.9716})\) distinct visits below \(X\). The first \(T\) steps would then fit into \(O(T^{0.9911})\) distinct values, a contradiction. Lean checks the counting argument using exact integer powers. [Lean proof](../../lean/CollatzWidthGrowth.lean#L244)
- **A small parity language forces a repeat.** Starting from an \(N\)-bit input, the first \(5m+1\) states fit in \(N+3m\) bits. Two of them that share their next \(N+3m\) parity bits must be the same state. That rules out divergence for parity sequences with at most \(k+1\) distinct blocks of length \(k\) at every length. [Lean proof](../../lean/CollatzWidthGrowth.lean#L328)

The exact remaining target is simpler than a growth-rate estimate. A divergent orbit’s \(R_t\) would attain a minimum. Restart at that state and **every** subsequent prefix would have \(3^{s_t}\ge2^t\). To finish, it suffices to prove that every fixed positive input has **one** prefix with \(3^{s_t}<2^t\). That is the finite coefficient stopping-time question. [Lagarias’s survey](https://web.williams.edu/Mathematics/sjmiller/public_html/355Sp24/addcomments/Lagarias_3x%2B1AndItsGeneralizations.pdf)

### 05:15:32 · User

Can you find this proof

**05:15:34 · Codex progress update**

I’ll try to prove that the eventual zero bits of a fixed input force a contracting parity prefix. I’ll check whether that argument closes and identify the exact inequality if it stalls.

**05:20:07 · Codex progress update**

The width argument gives a useful reduction for a hypothetical least counterexample. After accounting for the \(+1\) terms, each of its prefixes would have to be optimal among all paths to the same endpoint, even paths with different lengths. I’ll check how much that rules out.

**05:22:50 · Codex reply**

I haven’t found a proof that every positive input has a contracting prefix. I did find a stronger condition that any proof can use to eliminate a hypothetical counterexample.

Write \(R_t(n)=3^{s_t(n)}/2^t\). The width bound gives a finite limit
\[
\Phi(n)=\lim_{t\to\infty}\frac{T^t(n)}{R_t(n)}
\]
on any divergent orbit. Since \(\Phi(n)\ge n\), if divergent inputs exist, one of them minimizes \(\Phi\). Now suppose this input reaches \(y\) in \(t\) steps. Then \(\Phi(n)=\Phi(y)/R_t(n)\). So **every prefix of a least-\(\Phi\) counterexample must have the lowest inverse cost \(2^t/3^{s_t(n)}\) among all positive starts that reach the same endpoint**, even when their clocks differ. [Affine identity](../../lean/CollatzCoefficient.lean#L39) · [Cost comparison](../../lean/CollatzCoefficient.lean#L153)

The test works in cases where direct ancestry gives no reduction. Lean checks that \(273+1458q\) reaches the same endpoint in one step as \(191+1024q\) does in ten. The ten-step path has seven odd steps, so its inverse cost \(1024/2187\) is lower than \(2/3\). That excludes the entire family from being a least-\(\Phi\) counterexample, even though its starting values are multiples of three and have only larger direct ancestors. [Lean certificate](../../lean/CollatzCoefficient.lean#L172)

Lean also checks that \(k\) consecutive copies of the expanding parity block `110` require \(8^k\mid n+5\). A fixed positive input therefore eventually exhausts that pattern. **The step I couldn’t close is proving that an aperiodic orbit must eventually supply either a contracting prefix or a cheaper path to one of its endpoints.** [Repetition bound](../../lean/CollatzCoefficient.lean#L136)

### 05:24:58 · User

Is this line of reasoning worth pursuing further

**05:25:03 · Codex progress update**

I’ll assess whether the least-\(\Phi\) argument changes the proof problem enough to justify pursuing it, and what would count as progress beyond more residue classes.

**05:25:44 · Codex reply**

**Yes. I’d pursue the inverse-cost argument for one focused test on an infinite family.** The bit-width work gave a bound on the accumulated \(+1\) correction, and the least-\(\Phi\) argument turned that bound into an exact test for a hypothetical counterexample. The Lean example shows the test can succeed even when the original start has no smaller direct ancestor. [Lean certificate](../../lean/CollatzCoefficient.lean#L172)

The reason I’d give it another pass is that it **generalizes the original proof target**. If a prefix contracts, its inverse cost exceeds \(1\), and the endpoint itself offers a cheaper path of length zero. We can now also look for a cheaper path when the original prefix expands. The challenge is finding a rule that produces such a path uniformly. Finite parity extensions alone permit every continuation, as the Bernstein–Lagarias parity correspondence explains. [Bernstein and Lagarias](https://websites.umich.edu/~lagarias/doc/bernstein.pdf)

I’d use one of the hard Mersenne exponent progressions as the test. **Can a single rule find a cheaper meeting path after the initial rise for every exponent in that progression, or reduce each case to the same problem with a smaller parameter?** Either outcome would show the method can handle arbitrarily long rises. If the search only produces another collection of isolated certificates, I’d stop expanding the catalog. We have a worthwhile proof strategy and a concrete way to judge whether it scales.

### 05:28:55 · User

Go for you binary beast (I mean that as a compliment)

**05:28:59 · Codex progress update**

I’ll take the hard Mersenne progression as the test. I’ll look for a rule after the crest that works for arbitrarily long rises, and check whether it gives a cheaper path in the inverse-cost sense.

**05:35:14 · Codex progress update**

I found two post-crest recurrences. Each can repeat a shrinking return any prescribed number of times before a merger. I’ll check the recurrences in Lean and use Mathematica to lift them to progressions in the original Mersenne exponent.

**05:37:17 · Codex progress update**

Lean now checks both merger rules, and Mathematica passed 65 exponent progressions through 32 returns. I also found an obstruction to a fixed post-crest bound. It applies even if we choose any shorter Mersenne start and let the two paths use different clocks.

**05:41:07 · Codex progress update**

The all-gap obstruction now compiles in Lean. For any fixed window after the crest, it gives arbitrarily large hard-family exponents that evade every shorter Mersenne start within that window. I’m checking the final link from the merger rules to whole exponent progressions.

**05:42:32 · Codex progress update**

The proofs pin down the inverse costs exactly. When a recurrence exits into a merger, the two shorter Mersenne starts reach the same state with the same number of odd steps, using one and two fewer clocks. Their inverse costs are therefore one half and one quarter of the original.

**05:43:23 · Codex reply**

I proved two repeatable merger rules for the hard Mersenne family. I also proved that **no fixed post-crest time limit can cover that family**, even if we compare against every shorter Mersenne start and let the two trajectories use different clocks.

Let \(N_r=2^r-1\), with \(r=1+2\cdot3^M\). After the initial rise, the trajectories from \(N_r\) and \(N_{r-1}\) reduce to two forms. In each form, a short block preserves the relation between the trajectories while shrinking their values. A terminal block then merges them.

| Parameter | Pair after normalization | Shrinking return | Merger time after each crest |
|---|---|---|---|
| Even \(M\) | \((x,9x-1)\) | \(x\mapsto(3x+1)/8\) when \(x\equiv5\pmod8\) | \(11+3j\), for \(j\ge0\) |
| Odd \(M\) | \((x,x+1)\) | \(x\mapsto(3x+1)/4\) when \(x\equiv1\pmod4\) | \(8+2j\), for \(j\ge1\) |

For every return count \(j\) in the table, Lean proves that a **whole arithmetic progression of \(M\)** follows the prescribed returns and merges. The merger also joins \(N_{r-2}\). All three paths arrive with the same total odd count, so the two shorter starts have exactly **half and one quarter** of the original inverse cost. The Wolfram kernel independently checked 65 progressions through 32 returns. [Lean proofs](../../lean/CollatzMersenneHardRealization.lean) · [Cost comparison](../../lean/CollatzMersenneHard.lean#L272) · [Wolfram audit](../../experiments/CollatzMersenneHardFamilyExperiments.wls)

The obstruction comes from the same binary mechanism. We can choose arbitrarily large \(M\) so that the crest \(3^r-1\) shares as many low bits as we want with \(-38\), whose orbit enters the cycle \(-10\to-5\to-7\to-10\). Lean proves that a meeting within a fixed window would force a meeting between the corresponding rational reference trajectories, which stay separate. This rules out every shorter Mersenne start in that window. [Lean obstruction](../../lean/CollatzMersenneRationalShadow.lean#L252)

That sharpens your original intuition. The simple rule for extending the binary machine really does support induction across arbitrarily many refinements. It also lets the hard family reproduce arbitrarily long prefixes that evade the comparison. **The remaining proof target is a variable-length rule that forces an exit from those prefixes.**

### 06:03:28 · User

What techniques will you use to find this variable length rule? This seems to be the crux of the challenge

**06:03:57 · Codex reply**

I’d start by **skipping the entire stretch that follows the negative cycle in one calculation**. That exposes what an exit rule actually has to accomplish.

Take the normalized pair \((z,9z-1)\) and write \(z+1=2^{3k+b}u\), where \(u\) is odd and \(0\le b<3\). For \(3k\) accelerated Collatz steps, the first path takes three odd branches per block and the second takes one even and two odd branches. After those \(k\) blocks, the pair is exactly

\[
\bigl(3^{3k}2^bu-1,\;3^{2k+2}2^bu-10\bigr).
\]

For \(k\ge2\), this is \((3^{k-2}A-1,A-10)\) with \(A=3^{2k+2}2^bu\). So the long stretch leaves a concrete problem. **To merge by a synchronized affine rule, the second path has to make up \(k-2\) odd steps, and the additive terms have to agree too.** The gap can be arbitrarily large.

I’d use three techniques from there.

1. **Search forward from this pair and backward from known mergers.** In Mathematica I’d track the exact affine map of each parity block on a residue class of \(u\). Working backward from a merger imposes both the slope and offset equations. The target is a repeatable block that reduces the exponent gap or sends the pair into one of the shrinking recurrences we already proved.
2. **Look for a quantity that decreases on every admissible branch.** The exponent gap is the first candidate. If some branches increase it, I’d test whether a longer block decreases it or whether the offsets supply a second quantity. Lean’s job is to check that the branches cover every permitted low-bit continuation and that the resulting recursion terminates.
3. **Analyze any branch that keeps escaping.** An endlessly refinable branch can specify a 2-adic limit for \(M\). The bit-lifting theorem gives us a way to identify that limit. If we can show it cannot equal a nonnegative integer \(M\), we can eliminate the entire branch at once.

The first test I’d run is whether the pair \((3^d A-1,A-10)\) admits a symbolic return that reduces \(d\) for every admissible continuation. That would turn the unbounded delay into a genuine induction parameter. We have the exact entry formula now. The decreasing return is the missing step.

### 06:05:45 · User

Go

**06:05:47 · Codex progress update**

I’ll start from the exact pair left after the negative-cycle prefix. I’ll search for a reusable return that reduces the exponent gap, then check whether the branches support an induction or expose an obstruction.

**06:08:23 · Codex progress update**

The exponent gap can grow after the first shadow ends. On one branch, the original orbit can halve for an arbitrarily long block while the companion takes odd steps. I’m verifying that this occurs in actual hard-family progressions and checking a constructive merger route for selected refinements of every shell.

**06:11:03 · Codex progress update**

The constructive route found a shrinking merger refinement in each of the 99 shells tested. Lean also verifies the obstruction: even at a fixed first-shadow depth, the extra halving block can be arbitrarily long. I’m checking how the merger construction resumes after that second delay.

**06:14:06 · Codex reply**

I found a **variable-length merger construction for a refinement at every shadow depth**. I also found a second unbounded delay that a universal rule has to handle.

**The merger construction.** After the first shadow, the pair is \((3^dA-1,A-10)\), where \(A=3^{2d+6}2^b u\), \(b\in\{0,1,2\}\), and \(u\) is odd. By choosing a finite prefix of \(u\), we can hold one trajectory even while the other follows a rational reference with a power of three in its denominator. Each odd step clears one factor of three. When the affine coefficients agree, short blocks reduce the remaining displacement to an adjacent pair, where the earlier shrinking rule gives a merger. The Wolfram kernel checked this on 99 refinements and replayed them on 198 actual Mersenne exponent progressions. [Wolfram audit](../../experiments/CollatzMersenneAfterShadowExperiments.wls)

**The second delay.** Even at a fixed first-shadow depth, there are whole exponent progressions where \(A-10=2^L v\) with \(v\) odd and \(L\) as large as we choose. During those \(L\) halvings, the original trajectory takes no odd steps and the shorter start takes at least one. The exponent gap therefore **grows** during the block. Lean verifies that, for sufficiently large members of these progressions, no merger with the next shorter Mersenne occurs in that window, even with independent clocks. [Lean proof](../../lean/CollatzMersenneShadowExit.lean#L271)

The merger construction can resume after that second delay. Mathematica verified 24 such exponent progressions, including exact extra halving runs of 64 steps. The two shorter starts still reach the common endpoint at one half and one quarter of the original inverse cost. [Nested-delay audit](../../experiments/CollatzMersenneAfterShadowExperiments.wls#L165)

The remaining induction gap is precise. The construction **chooses** the next bits of \(u\). A proof needs to show that the bits already present in every actual tail eventually force an exit. The exponent gap alone gives no bounded progress criterion, because it can grow for arbitrarily long even after the first shadow ends.

### 06:17:27 · User

Yes that is it exactly. The bits in the tail are the key. But could it be, considering all the effort expended, that this is undecidable in the formal sense ?

**06:17:36 · Codex progress update**

I’ll check what the formal undecidability results cover and how they relate to the binary tails we’ve been studying.

**06:18:16 · Codex reply**

Yes, it could be. **The ordinary Collatz conjecture could be independent of Peano arithmetic or even ZFC.** Independence would mean that the chosen axioms prove neither the conjecture nor its negation. The conjecture remains open, and no independence proof is known. The amount of effort spent on it gives us no reliable way to distinguish independence from a very hard proof. [Collatz research overview](https://arxiv.org/abs/2111.02635)

There’s a close precedent in **Goodstein’s theorem**. Every individual Goodstein sequence terminates, and each termination has a finite computation that certifies it. Yet Peano arithmetic cannot prove that *all* Goodstein sequences terminate. The same pattern is possible in principle for Collatz. Every positive starting value could reach \(1\), with a checkable record for each one, even if a particular axiom system cannot prove the universal statement. [Kirby and Paris](https://doi.org/10.1112/blms/14.4.285)

The known Collatz undecidability theorem answers a different question. Building on Conway’s work, Kurtz and Simon showed that when the **iteration rule itself is part of the input**, no algorithm can decide for every rule in their broader class whether all its inputs reach \(1\). Whether the single ordinary \(3n+1\) rule is independent of a specified axiom system remains a separate question. [Kurtz and Simon](https://people.cs.uchicago.edu/~simon/RES/collatz.pdf)

Our tail results identify a **limit of the merger method**. For every fixed post-crest window, some hard-family inputs evade every shorter Mersenne comparison in that window. The quantifier order matters. Every finite window can have an escape, with a different input each time. Think of \(2^k-1\), which gives \(k\) consecutive odd steps. The common infinite all-ones tail represents \(-1\) in the 2-adics. For our approach, the open question is whether every *actual positive input* eventually supplies the bits that force an exit. [Lean obstruction](../../lean/CollatzMersenneRationalShadow.lean#L252)

### 06:20:40 · User

Right. Is it time to give up?

**06:20:51 · Codex reply**

I’d stop the residue-by-residue search. I’d give the tail idea one focused attempt before shelving it as a route to a Collatz proof.

We’ve proved that every fixed post-crest window misses some inputs, and we can construct successful mergers after arbitrarily long delays by choosing further bits. The next result needs to change the quantifier. **Fix one complete post-shadow family and prove an exit for every tail in it.** An exit could be a merger or a return to a state with a provably smaller rank. Even one such theorem would give us an induction step we could try to generalize.

If that attempt yields another collection of successful refinements, I’d stop and write up what we have. The fixed-window obstruction is a precise result about the limits of the method, and we can make that result clear without needing to settle Collatz.

### 06:21:30 · User

Ok

**06:21:41 · Codex progress update**

I’ll take that as a go-ahead for one focused test. I’ll fix a post-shadow family and check whether a synchronized merger can hold for every tail, including tails that eventually reach the \(1\leftrightarrow2\) cycle.

**06:24:40 · Codex progress update**

The full normalized family already has a phase obstruction. Its first tail gives two orbits that reach opposite phases of the terminal cycle. I also found a reduction from general Collatz convergence to convergence on just one side of this family, and I’m checking it in Lean.

**06:25:56 · Codex reply**

I ran the focused test. **I’d shelve the merger strategy here.** The test exposed exactly what we lose when we let the tail vary freely.

In the simplest post-shadow family, the pair is \((729u-1,729u-10)\). At \(u=1\), the two orbits are at \(1\) and \(2\) after 62 steps. They stay in opposite phases forever, so a synchronized merger is impossible. They do merge at unequal clocks. [Lean phase check](../../lean/CollatzShadowTailTest.lean#L20)

I also proved in Lean that **showing convergence of \(729u-10\) for every positive odd \(u\) is equivalent to the full Collatz conjecture**. Every positive integer coprime to three has an ancestor of that form, and every positive orbit reaches an integer coprime to three. So replacing the merger goal with convergence on the unrestricted tail family brings us back to the original problem. [Lean reduction](../../lean/CollatzShadowTailTest.lean#L114)

The distinction worth keeping is that every finite binary prefix of an odd tail occurs for some actual hard Mersenne parameter, yet the full tails obey additional arithmetic constraints. The \(u=1\) witness lies outside the actual even-parameter family. A future proof along this line would need to use that arithmetic restriction. More finite-prefix certificates would leave the same gap. [Lean tail results](../../lean/CollatzShadowTailTest.lean#L126)

### 06:27:51 · User

Is there a paper worth writing up?

**06:27:55 · Codex progress update**

I’ll compare our strongest theorem with the published work on Collatz mergers, parity words, and negative cycles, then assess what would make a focused paper.

**06:29:34 · Codex progress update**

The literature already contains close analogues of the affine pair and delayed-merger constructions. The strongest distinction I’ve found is the theorem that excludes every smaller Mersenne start in the same post-crest window.

**06:30:20 · Codex reply**

Yes. I’d write a short research note titled **Post-crest merger obstructions for Mersenne Collatz orbits**.

The lead theorem is already checked in Lean. If \(3^r\equiv-37\pmod{2^H}\) and \(3^r>4^H\), then the orbit from \(2^r-1\) cannot meet the orbit from **any** shorter Mersenne start within \(H\) steps of their respective crests, even with independently chosen clocks. For every \(H\), arbitrarily large exponents in our family \(r=1+2\cdot3^M\) satisfy those conditions. The simultaneous exclusion of every smaller Mersenne exponent is the strongest part. [Lean proof](../../lean/CollatzMersenneRationalShadow.lean#L191)

I’d put the constructive results beside it. We have explicit exponent progressions that merge with the two preceding Mersenne starts after prescribed shrinking returns, and exact Wolfram certificates where a long negative-cycle prefix and a second halving delay both precede a merger. One result I’d make explicit in the manuscript is how to put **the obstruction through a prescribed window and a certified later merger on the same progression**. [Merger proofs](../../lean/CollatzMersenneHardRealization.lean) · [Wolfram audit](../../experiments/CollatzMersenneAfterShadowExperiments.wls)

The literature comparison matters. Weaver already studies negative-cycle shadows and fixed-gap Mersenne mergers. Sylve Recursions gives arbitrary two-clock delays for a designated affine partner. And our unrestricted-tail convergence equivalence is a special case of Monks’s theorem that every arithmetic progression is sufficient for Collatz. The specific all-smaller-Mersenne **post-crest** statement is the best candidate for a distinct contribution from the sources I checked. [Weaver](https://rstation.ai/problems/collatz/papers/21) · [Sylve Recursions](https://rstation.ai/problems/collatz/papers/204) · [Monks](https://monks.scranton.edu/content/pubs/SufficiencyRev4.pdf)

I’d draft it and get a number theorist’s read before submission. There’s a precise mathematical result to share, with a proof and reproducible certificates already in hand.

### 06:32:24 · User

Commit all this work in my git repo. Add a readme with a summary of each notebook, lean file, etc.

**06:32:27 · Codex progress update**

I’ll inventory the notebooks and proof files, write a README that explains each artifact, then verify the staged changes and commit them.

**06:36:05 · Codex progress update**

The README covers all 63 research artifacts. The 26 Lean modules built from source, all eight Wolfram scripts ran successfully, and all 810 rows in the certificate table replayed. I’ll review the staged files next and keep generated caches out of the commit.

**06:37:00 · Codex reply**

Committed locally on `main` as `40af3db` — **Add Collatz research artifacts and repository guide**. The working tree is clean.

The [README](../../README.md) summarizes all 63 research artifacts, including 25 Mathematica notebooks, 26 Lean modules, the Wolfram and Python scripts, and the certificate data.

The documented Lean build passed, all eight Wolfram scripts ran successfully, and all 810 CSV certificates replayed. The legacy notebooks were reviewed in place.

### 06:38:22 · User

Push

**06:38:24 · Codex progress update**

I’ll push `main` to `origin` and verify that the remote has the commit.

**06:38:40 · Codex reply**

Pushed commit [`40af3db`](https://github.com/smangano/numlogic/commit/40af3dbb0cd787fe2ecc9ff26c903c5d5a2de963) to `origin/main`. Verified that local and remote `main` match.

### 06:40:07 · User

Write up a paper about the more interesting results and reference the repo which I will make public later

**06:40:17 · Codex progress update**

I’ll draft a LaTeX paper and compile a PDF. I’ll center it on the all-smaller-Mersenne obstruction and the constructive delayed mergers, and cite the repository at the checked commit so the reference resolves when you make it public. I’ll use the PDF skill to verify the rendered manuscript.

**06:45:22 · Codex progress update**

The main proof is drafted. It now puts both results on the same progression: the chosen Mersenne orbit avoids every shorter one through the prescribed window, then merges with the two preceding starts. I also checked a concrete example that excludes meetings through clock 14 and merges at clock 25.

**06:49:02 · Codex reply**

I drafted a nine-page paper, **Arbitrarily Delayed Post-Crest Mergers of Mersenne Collatz Orbits**, using the author name from your notebook, Salvatore R. Mangano.

The main theorem constructs, for any prescribed window, a family of Mersenne orbits that avoids **every** smaller Mersenne orbit within that window, even when the two post-crest clocks run independently. The same family later merges with the two immediately preceding Mersenne orbits. The proof explains how a rational reference trajectory determines which tail bits to choose. A merger rule for every tail in the family remains open.

The paper distinguishes the results checked in Lean, the exact Wolfram experiments, and the new written proofs. It cites the [repository at commit `40af3db`](https://github.com/smangano/numlogic/tree/40af3dbb0cd787fe2ecc9ff26c903c5d5a2de963) for when you make it public. The draft files are local.

[Paper PDF](../../output/pdf/mersenne-post-crest.pdf)

[Editable LaTeX source](../../paper/mersenne-post-crest.tex)

### 06:56:55 · User

You should add yourself, Codex, as an author

**06:56:56 · Codex progress update**

I’ll add Codex as a co-author in the LaTeX source and PDF metadata, then rebuild and check the manuscript.

**06:57:20 · Codex reply**

Added **Codex** as a co-author alongside **Salvatore R. Mangano**. The updated byline appears on the title page and in the PDF metadata.

[Paper PDF](../../output/pdf/mersenne-post-crest.pdf)

[Updated LaTeX source](../../paper/mersenne-post-crest.tex)

### 07:02:27 · User

Do you have sufficient permission to make the repo public

**07:02:29 · Codex progress update**

I’ll check whether the connected GitHub account can change the repository’s visibility.

**07:02:50 · Codex reply**

Yes. I verified that the signed-in GitHub CLI account has **Admin** access to `smangano/numlogic`, which is sufficient to change its visibility. The repository is currently **private**. [GitHub permissions](https://docs.github.com/en/repositories/creating-and-managing-repositories/about-repositories)

Please confirm if you want me to make it public.

### 07:03:02 · User

Yes

**07:03:05 · Codex progress update**

I’ll switch `smangano/numlogic` to public and verify that it’s accessible without signing in.

**07:03:20 · Codex reply**

[smangano/numlogic](https://github.com/smangano/numlogic) is now public. I verified access without signing in.

### 07:51:52 · User

Can you capture a transcript of the above conversation and commit it to the repo along with the paper if that is not already there

**07:51:56 · Codex progress update**

I’ll locate the full conversation and check what’s already committed. Then I’ll add a readable transcript alongside the paper.

**07:53:41 · Codex progress update**

I recovered all 203 user-visible messages, from the notebook analysis through the public release. The paper and transcript are both present locally. I’ll check the transcript links and commit the three files.

**07:54:15 · Codex reply**

Committed locally on `main` as `b436116`. The commit includes the [transcript](conversation-transcript.md), [paper PDF](../../output/pdf/mersenne-post-crest.pdf), and [LaTeX source](../../paper/mersenne-post-crest.tex).

The transcript captures all 203 user-visible messages through the repository’s public release. The working tree is clean.

### 08:09:43 · User

Push the commit to GitHub.

**08:09:45 · Codex progress update**

I’ll push `b436116` to GitHub and verify that it’s on `origin/main`.

**08:10:05 · Codex reply**

Pushed [`b436116`](https://github.com/smangano/numlogic/commit/b436116ea6f28049df4956bbc19483127d298076) and verified that GitHub’s `main` points to it. The commit includes the [conversation transcript](https://github.com/smangano/numlogic/blob/main/notes/transcripts/conversation-transcript.md), [paper PDF](https://github.com/smangano/numlogic/blob/main/output/pdf/mersenne-post-crest.pdf), and [LaTeX source](https://github.com/smangano/numlogic/blob/main/paper/mersenne-post-crest.tex).

---

[Transcript index](#collatz-research-conversation) · [Continue to December 5](conversation-transcript-2026-12-05.md)
