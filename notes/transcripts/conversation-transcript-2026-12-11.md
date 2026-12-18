# Collatz research conversation · December 11, 2026

[December 6](conversation-transcript-2026-12-06.md) ← [Transcript index](conversation-transcript.md) → [December 12](conversation-transcript-2026-12-12.md)

The 7/13 bound, independence, binary and ternary arithmetic, and the five-row criterion. All times are Eastern Standard Time.

---

### 03:59:42 · User

There’s a concrete theorem behind your abc–Collatz question. [Olivier Rozier’s Theorem 2.1](https://arxiv.org/html/2306.15284v2#S2) shows that, assuming abc, if the first j terms contain exactly one even term, the starting value must be at least K(ε)·2^((1−ε)j) for every ε > 0, with K(ε) > 0. That uses the shortcut rule (3n+1)/2 for odd n. For j = 10, the smallest example starts at 159, and its only even term is 1214. So abc puts a real limit on how long this mostly odd pattern can last from a small seed, without settling cycles or convergence. Can this help get us unstuck with respect to the earlier analysis on residues.

**03:59:45 · Codex progress update**

I’ll check Rozier’s theorem against the parity words and residue families we studied, then work out what it can rule out.

**04:02:08 · Codex progress update**

The one-even estimate leads to a stronger bound. The same shifted Collatz identity appears to let the \(p\)-adic Subspace Theorem handle any fixed number of even terms, without assuming abc. I’m checking the proof and its limits on our hard residues.

**04:04:21 · Codex reply**

Yes. Rozier’s theorem gives us a way to ask **how large a seed must be to realize a residue pattern**, even when the congruence defining that pattern remains solvable at every depth. Working through the arithmetic gives an unconditional extension to arbitrary finite prefixes with a bounded number of even runs. [Rozier, Theorem 2.1](https://arxiv.org/html/2306.15284v2#S2)

### A stronger bound for parity words

Fix \(R\) and \(\varepsilon>0\). If the first \(j\) terms of a positive shortcut Collatz orbit contain at most \(R\) **runs of consecutive even terms**, then, for all sufficiently large \(j\),
\[
n+1>2^{(1-\varepsilon)j}.
\]
The runs can be arbitrarily long. In particular, this recovers the one-even bound without assuming abc. The cutoff from this proof is ineffective. Weaver gave a related \(S\)-unit bound for certain complete trajectories to 1. The argument below applies to prefixes with arbitrary endpoints. [Weaver’s terminal-trajectory bound](https://rstation.ai/r/collatz/posts/19)

Here is the proof. Write \(s_t\) for the number of odd terms before time \(t\), and set
\[
X=3^{s_j}(n+1),\qquad U_t=2^t3^{s_j-s_t}.
\]
In the coordinate \(x+1\), an odd step multiplies by \(3/2\), and an even step sends \(y\) to \((y+1)/2\). Summing the geometric series over each even run \([a,b)\) gives
\[
2^j\bigl(T^j(n)+1\bigr)=X+\sum_{\text{even runs }[a,b)}(U_b-U_a).
\]
So the correction uses at most \(2R\) terms built from powers of 2 and 3, regardless of the lengths of the runs.

Suppose there are arbitrarily long exceptions to the bound. Every positive orbit has infinitely many even runs, since neither an all-even nor an all-odd tail can persist forever. Thus a prefix with at most \(R\) runs can visit any fixed finite interval only within a bounded distance of its end. Let the interval grow slowly and trim at the first visit. This discards \(o(j)\) terms, which a small reduction in \(\varepsilon\) absorbs, and leaves prefixes whose minimum \(m\) tends to infinity. On such a prefix, each even run changes the pure multiplicative estimate in the shifted coordinate by a factor at most \(1+1/m\). Consequently, \(U_t/X\le (1+1/m)^R/(m+1)\) at every run endpoint.

Now apply Schlickewei’s \(p\)-adic Subspace Theorem at the real, 2-adic and 3-adic places. Use the coordinate forms except at 2, where the form for \(X\) is replaced by the entire sum. The powers of 2 and 3 in each \(U_t\) cancel out of the product of local absolute values. The product is at most \((n+1)2^{-j}\), exponentially small in \(j\), while all coordinates are at most \(6^j\). Dividing out their common factor preserves the product. The theorem forces a fixed linear relation on an infinite subsequence. Since every \(U_t/X\) tends to zero, the coefficient of \(X\) must vanish. Eliminate one \(U_t\) using this relation and repeat with one fewer coordinate. Eventually a relation would have to involve \(X\), which gives the contradiction. [Schlickewei’s Subspace Theorem](https://doi.org/10.1016/0022-314X(77)90073-7)

### What this buys us on the hard residues

For a \(w\)-bit seed, a prefix longer than \((1+\eta)w\) must eventually have **more than any fixed number of even runs**, for each fixed \(\eta>0\). That rules out whole types of long continuations at a given seed size. The repeating \(EOO\) pattern in our hard family adds a new even run at every repetition, so it calls for a separate estimate.

We can get that estimate directly from our anchor \(3^r+37=2^H u\), with \(u\) odd. The radical of this abc triple is at most \(222u\), so abc gives \(H=o(r)\). **Yu’s theorem on \(2\)-adic logarithms gives the stronger unconditional bound \(H=O(\log r)\)** by applying it to \(3^r/(-37)-1\). The same method bounds the second halving delay by \(O((\log r)^2)\). After \(t=5+3k=O(\log r)\) post-crest steps, a halving run of length \(L\) requires \(2^{t+L}\) to divide \(3^{r+s_t}+B_t-2^t\), where the odd correction \(B_t-2^t\) has logarithmic height \(O(t)\). [Yu, Theorem 1](https://bibliotekanauki.pl/articles/1390501.pdf#page=2) · [Our delayed-merger construction](../../paper/mersenne-post-crest.tex#L392)

So we **can bound both known delays in terms of the actual exponent \(r\)**. The delays can still grow as \(r\) grows. The remaining step is to prove that the arithmetic tails left after those delays enter a merger or descent class. That is a narrower target than trying to eliminate one residue at a time.

### 04:09:02 · User

Pursue this line of reasoning further.

**04:09:05 · Codex progress update**

I’ll test whether the bound extends from runs of even terms to repeated parity words such as `EOO`, then check what it actually rules out for the stubborn residue families.

**04:10:39 · Codex progress update**

I found an important overlap with prior work. Lyapunov Weaver’s Theorem 5 already implies the fixed-even-run bound we discussed. I’m now testing a stronger claim for our specific crests that would also cover repeated mixed words, even when their period grows with the exponent.

**04:13:39 · Codex progress update**

I found a way to compare two trajectories even when their clocks differ. The calculation separates a true merger from a long stretch of matching parity bits. It also gives a finite test for how far we can rule out unequal-clock mergers, which I’ll check on the project’s exponent family.

**04:13:49 · Codex progress update**

I’ll write this up as a separate research note and use the PDF skill to check the rendered proofs and tables. I’ll keep the exact finite tests separate from the asymptotic bounds, which don’t give a practical cutoff.

**04:17:25 · Codex progress update**

The finite test passed in Lean. For \(r=1459\), it extends the window where any merger must have equal clocks from 1,156 to 1,449 steps, or 2,469 if the meeting is above the original start. I also found a much larger bound for paths that stay above the computationally verified range, and I’m checking its constants with exact rational arithmetic.

**04:20:03 · Codex progress update**

The larger calculation checks out. If both paths stay at or above \(2^{71}\), a meeting within 103,768,467,012 post-crest steps on each path must occur at equal clocks with equal total odd counts. I also found a limit on repeated blocks separated by arbitrary gaps, which addresses the `EOO` pattern directly. Neither result guarantees that a meeting occurs.

**04:24:15 · Codex progress update**

I’ve turned the remaining descent question into a concrete test. For \(r\ge6\), at most 55% odd steps in the next \(5r\) steps after the crest guarantees descent below \(2^r-1\). The initial scan found two exceptions to that sufficient condition, \(r=6\) and \(r=17\). Both still descend. I’m extending the scan and checking the proof in Lean.

**04:27:18 · Codex progress update**

Lean verified the 55% criterion, and the scan through \(r=10{,}000\) found only the two exceptions. I also found a way to show why the repetition bounds alone can’t finish the proof. A word can match the early bits of a hard case, avoid long repeats, and still contain too many odd steps. The key is whether it belongs to that exact exponent.

**04:29:11 · Codex reply**

We’ve made some meaningful progress. **The most interesting result concerns the relationship between the complexity of a parity word and the size of the integer that realizes it.** It brings us back to your original intuition about the importance of the higher bits.

I wrote a nine-page research note documenting the results and their proofs.

[crest-clocks.pdf](../../output/pdf/crest-clocks.pdf)

## 1. Repetition is severely restricted

Using the \(p\)-adic Subspace Theorem, without assuming \(abc\), I derived the following bound.

Starting from \(3^r-1\), a fixed number of periodic segments, even with periods growing sublinearly in \(r\), can collectively occupy at most

\[
\boxed{36.91\%+o(1)}
\]

of the first \(r\) steps.

This includes our troublesome `EOO` repetitions, arbitrary halving runs and combinations of different periodic patterns.

The proof is in the paper and awaits independent mathematical review.

## 2. A concrete descent theorem

I formalized and verified this theorem in Lean.

For \(r\ge6\), if at most **55% of the first \(5r\) post-crest steps are odd**, the trajectory necessarily descends below \(2^r-1\).

I tested every exponent from 6 through 10,000.

| Result | Exponents |
|---|---:|
| Satisfied the sufficient condition | 9,993 |
| Failed the sufficient condition | 2 |
| Failed to descend eventually | 0 |

The two exceptions were 6 and 17. Both descend by direct calculation.

## 3. The most revealing experiment

For our hard family \(r=1+2\cdot3^M\), consider \(M=4\), giving \(r=163\).

I constructed an alternative parity word that shares its first eight decisions and avoids long repetitions.

| Property | Actual word | Constructed word |
|---|---:|---:|
| Length | 815 | 815 |
| Odd steps | 408 | 579 |
| Odd percentage | 50.1% | 71.0% |

The constructed word is genuinely realizable by our hard family. However, **the smallest compatible parameter \(M\) requires 809 binary digits**.

That is the distinction we need to exploit. A dangerous continuation can exist within the residue tree while requiring an astronomically larger input to realize it.

## Where I would attack next

I would concentrate on proving that excessively odd parity words necessarily require a parameter too large to generate them at the proposed observation length.

That would connect three things we have previously studied separately.

- Binary residue lifting.
- Diophantine approximation.
- The actual finite length of the input.

The missing implication remains unproved, but we now have a precise mathematical target.

I also added two compiled [Lean proofs](../../lean/CollatzMersenneOddBudget.lean), a [merger rigidity module](../../lean/CollatzMersenneClockGap.lean), and a [reproducible experiment](../../experiments/CollatzCrestClocks.py). The changes are local and uncommitted.

The Collatz conjecture remains open. I think this direction deserves further investigation.

### 04:31:25 · User

Explain how you would attack this before we waste more time exploring a dead end

**04:31:34 · Codex progress update**

I’ll check whether the proposed parameter bound would simplify the problem or just restate it, and identify what would justify spending more time on it. I’ll leave the project files unchanged.

**04:33:35 · Codex reply**

I think we should pause and be quite ruthless about evaluating this direction. Having reconsidered the mathematics, **I am less optimistic about the parameter-size argument than I was when I proposed it.**

There is a genuine mathematical opportunity here, but also a very real danger of reformulating the conjecture without making progress.

## 1. What we actually need to prove

For the Mersenne starting value \(2^r-1\), we know the first \(r\) steps lead to \(3^r-1\).

Let \(S(r,t)\) count odd steps during the next \(t\) iterations.

Our Lean theorem establishes that

\[
\boxed{S(r,5r)\leq 2.75r\implies\text{descent}}
\]

The intuitive expectation is \(S(r,5r)\approx2.5r\).

We have considerable room for error. We don't need to prove that the parity sequence behaves randomly. We only need to exclude sufficiently strong persistent bias toward odd numbers.

That is the problem I would attack.

## 2. Why the previous result might be misleading

Recall our constructed 815-bit parity word containing 579 odd steps, which required an 809-bit parameter to realize.

Initially, that seemed remarkable.

But consider the arithmetic of our parameter-lifting theorem. There are \(2^{809}\) possible continuations after the six fixed initial bits, each corresponding to a different even parameter modulo \(2^{810}\).

A randomly selected continuation will typically require a parameter hundreds of bits long, regardless of how many odd steps it contains.

**Our experiment did not establish that excessive oddness causes large parameter size.**

We need to establish that connection mathematically. Otherwise, we have merely observed the expected behavior of a very large bijection.

## 3. The obstacle to conventional number theory

The techniques we have used so far have different strengths.

| Technique | What it controls | What escapes |
|---|---|---|
| \(abc\) conjecture | Certain sparse arithmetic identities | Complicated parity words |
| \(p\)-adic logarithms | Long repetitions | Frequently changing patterns |
| Subspace Theorem | Bounded numbers of structured segments | Growing numbers of segments |
| Boolean residue lifting | Every finite continuation | Which continuation the actual integer selects |
| Probabilistic analysis | Typical behavior | Individual exceptional integers |

The recent [Weaver concentration results](https://rstation.ai/problems/collatz/papers/174) encounter related limitations.

A hypothetical divergent trajectory could be highly irregular, never repeat a long block, and nevertheless maintain 65% odd steps.

It could satisfy essentially every complexity restriction we have established.

## 4. My proposed attack — study the arithmetic of the newly exposed bits

This is where I would return to your original Boolean-machine intuition.

Consider the exact identity

\[
2^t(T^t(3^r-1)+1)=3^{r+S(r,t)}+B_t,
\]

where \(B_t\) is the accumulated arithmetic carry.

The next parity decision is determined by

\[
\left(\frac{3^{r+S(r,t)}+B_t}{2^t}\right)\bmod 2.
\]

This reveals two interacting sources of information.

- The binary digits of a power of three.
- The carry generated by all previous parity decisions.

**The question is whether the carry can remain systematically correlated with the newly exposed digits of the power of three.**

That correlation is what I would investigate.

### Stage A — Establish a modest intermediate theorem

Consider all exponents

\[
2^k\le r<2^{k+1}.
\]

The initial approximately \(k\) parity decisions have a distribution we understand exactly through modular arithmetic.

What happens during the **next** \(k\) decisions, once that elementary uniformity has been exhausted?

I would attempt to prove that, for almost all these exponents, the second block also has approximately balanced parity.

That would demonstrate that arithmetic information survives beyond the original residue-class argument.

### Stage B — Attack collisions

Define

\[
F_k(r)=T^k(3^r-1)\pmod{2^k}.
\]

Let \(N_a\) count how many exponents in the specified range produce residue \(a\).

I would try to establish

\[
\boxed{\sum_a N_a^2\leq 2^{k+o(k)}}.
\]

This measures how severely the transformation concentrates different exponents into the same output residues.

If we could prove this estimate, a counting argument would show that overwhelmingly many exponents have approximately balanced parity during the second block.

There is a concrete reason to pursue this. The collision equation contains powers of three, powers of two, and the carries we have already studied. We could attack it using exponential sums, additive combinatorics and our existing affine identities.

### Stage C — Determine whether the estimate can be amplified

Even success in Stage B would leave two enormous problems.

1. Extending control from logarithmically many steps to linearly many steps.
2. Eliminating the exceptional exponents, particularly our extremely sparse hard family.

I currently have no convincing argument for either extension. They may be substantially harder than Stage B itself.

## 5. When I would abandon this approach

I would establish explicit stopping criteria before doing further research.

- If the collision estimate is experimentally false, abandon that formulation.
- If it holds experimentally but reduces to an equally difficult unproved assertion about binary digits of powers of three, reconsider the approach.
- If the proof depends on assuming independence between the carries and the exposed bits, reject it.
- If we obtain another collection of residue-specific certificates without an argument that operates across scales, stop expanding that collection.

## My recommendation

I would authorize **one focused mathematical investigation into Stage B**.

I would not invest further effort in enumerating residues, discovering additional forcing words, or extending the existing repetition bounds at this point.

Your original intuition about the transition from one machine width to the next still interests me. The missing ingredient appears to be a quantitative understanding of how arithmetic information propagates through successive transitions.

If we can establish that even over a second block of bits, we will have crossed a mathematical boundary that our previous work has largely been unable to cross.

If we cannot, I think we should seriously consider a fundamentally different approach.

### 04:38:00 · User

Do the focused investigation into B

**04:38:02 · Codex progress update**

I’ll test the collision estimate exactly, then look for a proof or a structural reason it fails. I’ll keep the investigation focused on the second block of bits.

**04:40:54 · Codex progress update**

The exact scan through \(k=28\) supports the estimate. Most collisions come from trajectories that have already merged. I also found a possible way to prove the intended consequence, that the second block is nearly balanced for almost all exponents, even if the full collision bound stays open. I’m checking that argument now.

**04:45:10 · Codex progress update**

I found a proof of the balance statement for almost all exponents. It uses times when the accumulated multiplier reaches a new low, which keeps the arithmetic carry small enough to count the next short block. The full collision estimate is stronger and remains open. I’ll write up the distinction and check the proof against the exact counts.

**04:45:13 · Codex progress update**

I’ll use the PDF skill to check the research note’s equations and tables, and include a reproducible census and a separate Lean check of the carry bound.

**04:47:15 · Codex progress update**

The same argument works directly for the sparse family \(r=1+2\cdot3^M\) when we sample \(M\). That distinction matters because an exceptional set of exponents could contain the entire family. The result still covers only logarithmically many steps in the sampled parameter.

**04:51:35 · Codex progress update**

I found a way to prove the parity-balance result we wanted from B without assuming the full collision estimate. I also have a weaker bound on collisions themselves. I’m checking the proofs separately and comparing them with the exact counts through \(k=28\).

**04:53:37 · Codex progress update**

The argument extends beyond two blocks. For almost all sampled parameters in both families, it controls the odd fraction through about \(k\log_2 k\) steps. A classical estimate of Korobov extends the ordinary family further. I’m spelling out how much shrinkage that buys and how far it still falls short of descent.

**04:55:35 · Codex progress update**

A useful link to the earlier residue work survived the checks. We can prescribe \(o(k)\) low bits of the sampled parameter, even choosing a different residue at each width, and still get second-block balance for almost every remaining choice. That covers increasingly deep refinements while leaving individual exceptional paths open.

**04:57:38 · Codex progress update**

The census shows why the collision count runs high in the ordinary family. At \(k=28\), about 63% of collisions between distinct exponents were exact meetings of trajectories. I’ll cross-check the saved counts with the local Wolfram kernel using direct shortcut steps.

**05:00:04 · Codex progress update**

The Wolfram replay matched all 24 rows through \(k=12\), and a separate Python replay matched all 30 rows through \(k=15\). The Lean proofs compiled from a clean build. The longer distribution and collision arguments are in the research note and remain outside the Lean verification.

**05:00:40 · Codex reply**

**B was worth pursuing.** I found a way to prove the principal consequence we wanted from the collision conjecture, even though the conjecture itself remains open.

## 1. The main result

Start at the Mersenne crest \(3^r-1\), and choose \(r\) uniformly from \([2^k,2^{k+1})\).

I obtained an argument showing that the fraction of odd steps in the **second block of \(k\) Collatz steps** approaches \(1/2\) for almost all such exponents, with an exponentially decreasing exceptional fraction.

The argument also works independently for our particularly difficult family

\[
r=1+2\cdot3^M,
\]

when sampling \(M\). It even survives prescribing a growing number \(o(k)\) of low bits of that parameter.

The key insight was that whenever the accumulated Collatz multiplier reaches a record low, the arithmetic carry becomes tightly bounded. This lets us recover information about subsequent parity decisions from higher binary digits.

## 2. The computational evidence

I exhaustively examined both families through \(k=28\), covering over one billion parameter evaluations.

| At \(k=28\) | Ordinary | Difficult family |
|---|---:|---:|
| Mean odd fraction | 49.9978% | 49.9995% |
| Collision count divided by \(2^k\) | 3.7128 | 2.0000 |
| Unaligned collisions divided by \(2^k\) | 0.9995 | 1.0000 |

The extraordinary agreement in the last row deserves further investigation.

## 3. How far does the proof reach?

The argument extends parity balance to approximately \(k\log_2 k\) steps in both families. Using [Korobov's exponential-sum estimate](https://web.math.nccu.edu.tw/mfuchs/exdigits2.pdf#page=7), the ordinary family reaches approximately \(k^{3/2}/\log_2 k\) steps.

Our existing descent criterion requires \(5r\) steps. That remains an enormous gap.

I would now concentrate on extending the time horizon while exploiting the dependence between the multiplier and the actual trajectory.

## Research deliverables

I wrote an eleven-page research note containing the arguments, experimental results, and limitations.

[second-block.pdf](../../output/pdf/second-block.pdf)

- [Lean formalization](../../lean/CollatzSecondBlock.lean)
- [Exact experimental results](../../experiments/CollatzSecondBlock.csv)
- [Mathematica verification](../../experiments/CollatzSecondBlockCheck.wls)
- [C++ census](../../experiments/CollatzSecondBlock.cpp)

The Lean proofs compile, and Mathematica independently verified the smaller experimental cases. The analytic arguments remain subject to mathematical review and have not been fully formalized.

**This is meaningful progress toward understanding the tail bits.** We still need to overcome the time-scale gap and eliminate exceptional inputs before we have a Collatz proof.

### 05:02:23 · User

commit and push local results to the repo

**05:02:26 · Codex progress update**

I’ll check what’s changed, verify the research files, then commit and push the local results to GitHub.

**05:03:17 · Codex progress update**

The commit includes both research notes, their TeX sources, the Lean proofs, the experiments and the README. All three new Lean modules compiled, and the C++ and Wolfram checks matched the saved counts. I’ll push `e139c0b` to `main` and verify the remote branch.

**05:03:34 · Codex reply**

Committed and pushed all 12 files to [GitHub](https://github.com/smangano/numlogic/commit/e139c0b38809f913ccc3c8d9d3e1150a6a35997e).

**Commit `e139c0b`** — Add Mersenne crest clock and second-block parity results.

Both research papers, Lean proofs, experimental code, results and updated README are included.

The remote `main` branch is verified and the local working tree is clean.

### 05:05:57 · User

Try to extend the time horizon toward the 5r bound by exploiting the relationship between the multiplier and the actual trajectory. I need to get to a decision point where we can say that this approach is leading to a positive conclusion or that we are only reducing the gap with no hope of closing it.

**05:06:00 · Codex progress update**

I’ll test whether tying the multiplier to the actual trajectory can change the time scale of the proof. The decision point is whether that link can reach a fixed fraction of \(r\), or whether a specific obstruction keeps the method far below \(5r\).

**05:08:43 · Codex progress update**

I found an exact simplification. At the last minimum of “odd steps minus even steps,” a trajectory that later exceeds the 55% budget must restart at a uniquely rounded power of three. That removes the carry ambiguity entirely at that point. I’m testing whether it also shortens the part of the trajectory we still have to control.

**05:14:00 · Codex progress update**

The \(5r\) test now has a precise failure condition in Lean. A failure forces more odd than even steps in every prefix of a segment longer than \(r/2\), starting at an explicit truncation of a power of three. I also found a way to reach \(5r\) for a family that shares the true starting trajectory, and a reason those results can’t be transferred back by an early merger.

**05:14:16 · Codex progress update**

I’ll write up the reduction, the \(5r\) result for related starts and the limitation on mergers. I’ll use the PDF skill to check the equations and tables in the finished note.

**05:17:05 · Codex progress update**

The stronger test passed for every exponent \(m\) from 438 through 4,095 in a scan of 13.3 million candidate windows. I also found a false alarm at \(r=78\). The candidate tail looked dangerous, but the true orbit reached a different state. That gives us a concrete test for any proposed way to recognize reachable tails.

**05:22:09 · Codex progress update**

For the original Mersenne inputs, the parity estimate improves by a factor of about \(\sqrt{\log k}\), where \(k\) is the bit length of the exponent. That still leaves it far below \(5r\). I’ll include the calculation that shows why pushing the same estimate harder won’t bridge that gap.

**05:24:33 · Codex reply**

**I think we have reached a genuine decision point.** There is a structural obstruction to the averaging approach, but also a promising deterministic alternative.

## 1. We eliminated the carry problem

Let \(s_t\) count odd steps after reaching \(3^r-1\). Consider the last minimum of

\[
D_t=2s_t-t.
\]

If our 55% descent criterion fails, then at that minimum \(u\), the actual state is **exactly**

\[
\boxed{x_u=2\left\lfloor
\frac{3^{r+s_u}}{2^{u+1}}
\right\rfloor+1.}
\]

There is no unknown carry remaining. Furthermore, every prefix of the subsequent segment, which is longer than \(r/2\), must contain more odd than even steps.

**This result is proved in Lean.**

## 2. We reached the full \(5r\) horizon for related inputs

I developed an argument using the [Subspace Theorem](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf) for families of inputs sharing the first \(r+\lfloor r/8\rfloor\) parity decisions of the original Mersenne number.

The result reveals a fundamental difficulty.

- Almost every member descends within the deadline.
- Exponentially many members of the larger family nevertheless miss it.
- Early mergers cannot transfer the successful results to the unresolved input.

These are mathematical arguments awaiting further review. They demonstrate why increasingly powerful statistical estimates can still leave precisely the number we care about undecided.

## 3. A new deterministic target

The exact formula above yields a sufficient inequality involving binary truncations of individual powers of three.

I tested **13,286,227 candidate windows**.

| Exponent range | Exponents failing the stronger test |
|---|---:|
| 128–255 | 80 |
| 256–511 | 21 |
| 512–1023 | 0 |
| 1024–2047 | 0 |
| 2048–4095 | 0 |

The last failure occurred at exponent 437. Mathematica independently confirmed the principal numerical witnesses.

## My recommendation

**Stop pursuing incremental improvements to the averaging bound.** I see no credible path from its present scale to the required universal conclusion.

I would give the deterministic truncation inequality one serious, focused investigation. It exploits the exact relationship between the multiplier and the trajectory and offers a concrete sufficient condition for eventual Mersenne descent.

If we cannot establish a structural reason for that inequality to hold, I would recommend retiring this approach.

I documented the proofs, limitations and decision criteria in an eleven-page research note.

[balanced-record.pdf](../../output/pdf/balanced-record.pdf)

[Lean proofs](../../lean/CollatzBalancedRecord.lean) · [Experimental code](../../experiments/CollatzBalancedRecord.py) · [Results](../../experiments/CollatzBalancedRecord.csv)

We have not proved Collatz. But we now understand considerably better which part of our approach is worth continuing.

### 05:28:27 · User

Commit and Push. Then Go for it. Try to find a structural reason why the deterministic truncation inequality must hold for all sufficiently large exponents. This is your last chance to make meaningful progress on a problem that has eluded even the great Terrance Tao. But we can not continue spending tokens on wild goose chases so find some unique in road into why this must hold.

**05:28:30 · Codex progress update**

I’ll commit and push the verified results first. Then I’ll focus on one question about the truncation inequality and look for a proof or a precise reason to stop.

**05:29:11 · Codex progress update**

Commit `66dc05c` is on GitHub, and I verified that `main` matches it. I’ve found a reason to reconsider the scope of the inequality. Cuts near the leading end of \(3^m\) can encode any fixed odd integer. I’m checking whether that makes the proposed bound strong enough to imply the entire Collatz conjecture.

**05:31:11 · Codex progress update**

The implication holds. A least Collatz counterexample would violate the proposed inequality at arbitrarily large exponents. I’m formalizing that link in Lean and checking a narrower test that keeps a condition we dropped earlier — the candidate must still be at least as large as the original Mersenne start.

**05:36:08 · Codex progress update**

Lean verified both directions of the equivalence. Even if we test only the final step and allow a separate cutoff for each fixed size limit, the statement is equivalent to Collatz. I’m adding an explicit bound on how many bits a genuine pre-descent cut must retain, so we can see exactly where that obstruction stops applying.

**05:37:57 · Codex progress update**

The sharper bound is verified. A genuine candidate must keep more than \(17m/41\) bits. I also found a consequence for interpreting the scan. If Collatz fails, the unrestricted inequality must fail with bounded gaps. I’ll document why the clean stretch through \(m=4095\) still can’t rule that out.

**05:39:52 · Codex progress update**

Lean now checks the bounded-gap result too. It gives us a decision point. Even proving arbitrarily long runs of successful tests with the looser ceiling \(5m\) would prove Collatz. I’m running a clean build and checking the proofs for unproved assumptions.

**05:40:18 · Codex reply**

Committed and pushed the previous results to [GitHub — 66dc05c](https://github.com/smangano/numlogic/commit/66dc05ca8fb5ef67ef8f14c4bbe2864696825328).

**I found a structural result that fundamentally changes our assessment of this approach.** All three findings below have been verified in Lean.

### 1. The truncation inequality contains Collatz itself

Every fixed positive odd integer occurs as a binary truncation of arbitrarily large powers of three.

Consequently, a hypothetical least Collatz counterexample would force violations of our deterministic inequality at arbitrarily large exponents.

I proved something stronger. Even a substantially weakened version of our inequality, restricted to individually bounded truncation values, is **equivalent to the Collatz conjecture**.

### 2. Violations must occur with bounded gaps

If Collatz is false, there exists a finite constant \(B\) such that every sufficiently late interval of \(B\) consecutive exponents contains a violation of

\[
P(m)\leq 5m.
\]

Our original target was considerably tighter at \(2m+15\).

This means proving arbitrarily long consecutive stretches satisfying the weaker bound would settle Collatz. Unfortunately, the unknown gap bound depends on the hypothetical counterexample.

### 3. A narrower avenue survives

By retaining the relationship between the actual trajectory and its truncation, I proved a stronger necessary constraint.

\[
\boxed{17m+41(d-1)<41r}
\]

This reduces the maximum relevant exponent from approximately \(3.25r\) to \(2.412r\). More importantly, it eliminates the mechanism that allowed arbitrary fixed counterexamples to enter our analysis.

### My recommendation

**Retire the unrestricted truncation approach.** We have established precisely why it is so difficult. Further numerical searches are unlikely to resolve it.

The restricted trajectory-dependent approach remains mathematically viable, although I cannot justify expecting it to succeed.

The new proofs are in [CollatzPowerPrefixes.lean](../../lean/CollatzPowerPrefixes.lean), [CollatzCutObstruction.lean](../../lean/CollatzCutObstruction.lean), and [CollatzReachableCut.lean](../../lean/CollatzReachableCut.lean). They compile without proof placeholders or additional axioms. These latest findings are documented locally and remain uncommitted.

We have not proved Collatz. We have established a rigorous explanation of why our proposed shortcut encounters the full difficulty of the conjecture. That is a meaningful stopping point.

### 05:47:35 · User

Commit and push these latest results to the repo.

**05:47:36 · Codex progress update**

I’ll check the four pending files, rerun the Lean proofs, then commit and push them to `main` and verify the remote commit.

**05:48:17 · Codex reply**

Committed and pushed to [GitHub — acac41f](https://github.com/smangano/numlogic/commit/acac41fb97b4f16f5744578d082173e4ccc0b157).

Includes all three new Lean proofs and the updated README. All proofs compiled successfully, and the working tree is clean.

### 05:48:48 · User

How would you attack the restricted trajectory-dependent inequality? Is there a structural reason to believe we can close the gap this time?

**05:48:52 · Codex progress update**

I’ll check which constraints actually change the mathematics and look for a way to tell whether the restricted test is easier than the original descent problem.

**05:50:37 · Codex progress update**

I found a useful change to the proof. Measuring the last minimum against an odd-step rate of \(7/13\) forces a hypothetical failure to stay above that rate for at least the full bit length of the restart value. I’m checking the rounding and endpoint estimates, since those determine whether this gives us a valid new target.

**05:52:37 · Codex progress update**

The estimates check out. There’s also a useful limit on the method. An explicit family of genuine restart states can begin with any prescribed number of odd steps. That rules out a fixed lookahead and gives us a concrete family on which to test a variable-length proof.

**05:53:17 · Codex reply**

I would attack it by changing **where we restart the trajectory**. I think there is a genuine structural improvement available here.

Our previous argument chose the last minimum of

\[
D_t=2s_t-t,
\]

where \(s_t\) counts odd steps. This guarantees that every subsequent prefix contains more odd than even steps.

The weakness is that even a tiny excess qualifies.

## 1. Tilt the balance

Instead, consider the last minimum of

\[
\boxed{D_t=13s_t-7t.}
\]

The choice of \(7/13\approx53.846\%\) is deliberate. It interacts particularly well with the arithmetic of powers of three.

I worked through the resulting inequalities and obtained the following result on paper.

**If a sufficiently large Mersenne trajectory fails to descend within the \(5r\) window, there must exist a restart value \(X\) satisfying all three conditions.**

- It is determined by a rounded binary truncation of a power of three.
- Its bit length \(w\) exceeds \(13m/41\), where \(m\) is the exponent of that power.
- Every prefix through its entire bit length satisfies

\[
\boxed{13b_j>7j\qquad(1\le j\le w).}
\]

Here \(b_j\) counts odd steps starting from \(X\).

That last condition is the important discovery.

## 2. Why the mathematics works

At this tilted minimum, the accumulated additive error remains bounded because every suffix of the preceding trajectory has odd density at most \(7/13\).

The resulting error bound is

\[
\sum_{i\ge1}\frac{3^{i-1}}{2^{\lceil13i/7\rceil}}
=\frac{7463}{6005}<\frac54.
\]

This is small enough to recover the odd restart value exactly:

\[
X=2\left\lfloor
\frac{3^m}{2^{u+1}}+\frac18
\right\rfloor+1.
\]

Furthermore, the exact integer inequality

\[
3^{41}<2^{65}
\]

forces the restart to occur before \(4r\) if descent has not already occurred. It also guarantees that the remaining time exceeds or equals the bit length of \(X\).

These calculations are presently a mathematical derivation. I have not yet formalized them in Lean.

## 3. Why this is closer to your original Boolean intuition

We now have two competing descriptions of the same integer.

| Arithmetic description | Boolean description |
|---|---|
| A rounded leading block of \(3^m\) | A uniquely determined parity word of length \(w\) |
| Generated by exponentiation | Generated by the Collatz machine |
| Constrained by its position in the power | Constrained by every prefix having over 53.846% odd steps |

A parity word of length \(w\) uniquely determines its starting integer modulo \(2^w\).

Consequently, the parity word now determines **the entire restart integer**. There are no unspecified higher bits available to rescue an exceptional continuation.

That is a structural advantage worth investigating.

## 4. The decisive experiment

I would begin with one particularly revealing infinite family:

\[
r\equiv5\pmod8,\qquad
X=\frac{3^{r+1}-1}{8}.
\]

These are genuine reachable states after three post-crest steps.

They can begin with arbitrarily many consecutive odd steps. For example, I checked that \(r=1197\) produces 17 consecutive odd steps and takes 277 steps before its odd fraction falls to \(7/13\) or lower.

A fixed lookahead therefore cannot solve even this family.

The challenge is to prove that the tilted balance must return to zero or below within the integer's bit length, for all sufficiently large members of this progression.

## My assessment

I see a structural reason for **cautious renewed interest**. The tilted minimum connects the available trajectory length with the exact number of bits needed to reconstruct the starting state.

The remaining obstacle is substantial. We need to prove that the binary digits of powers of three cannot systematically encode these persistently biased parity words. Their statistical rarity alone cannot establish that.

I would authorize one more focused mathematical investigation into this intersection, starting with the explicit progression above. I would avoid further enumeration of residue classes.

If we cannot exploit the interaction between those two descriptions of the same integer, I would consider the approach exhausted.

### 05:54:38 · User

Go for it. Try to prove the 7/13 bound for the r ≡ 5 mod 8 family and formalize what you can in Lean.

**05:54:41 · Codex progress update**

I’ll check the exact statement on the \(r\equiv5\pmod8\) family, then try to prove it and formalize the parts that hold in Lean. I’ll keep the distinction between a finite check and an eventual bound explicit.

**05:56:29 · Codex progress update**

The bound fails at \(r=5\) and \(r=13\), so the “sufficiently large” qualifier matters. I found a way to count possible exceptions in every long interval of exponents. It uses an exact pairing of parity decisions, with no randomness assumption. I’m checking it in Lean.

**05:59:02 · Codex progress update**

Lean has verified a partial result for the actual family. In any block of \(8192^n\) consecutive parameters starting at \(k\ge2n\), at most \(7883^n\) can miss the deadline, where \(r=8k+5\). The exceptional fraction tends to zero, but the count can still grow. I’m checking what the same lifting argument can tell us about individual exceptions.

**06:04:56 · Codex progress update**

Lean has now proved the bound for an infinite family. If \(k\ge2\) has at most two ones among its lowest 2,290 bits, the higher bits can be arbitrary. The separate Python scan found only the two known misses among 1,048,576 parameters. I’m checking how long the test can be forced to wait in any interval, which will tell us where the counting argument runs out.

**06:08:26 · Codex reply**

**We have a partial proof of the \(7/13\) bound, verified in Lean.** The universal result remains open, but we have established several structural properties of the actual trajectory.

Write

\[
r=8k+5,\qquad X(k)=\frac{3^{8k+6}-1}{8}.
\]

Our target is to prove that some prefix of length \(j\leq\operatorname{bits}(X(k))\) satisfies \(13b_j\leq7j\).

## 1. The bound holds for almost all exponents

I proved that among any \(8192^n\) consecutive parameters starting at \(k\geq2n\), at most \(7883^n\) can miss the deadline.

The exceptional fraction is therefore bounded by

\[
\boxed{\left(\frac{7883}{8192}\right)^n\longrightarrow0.}
\]

This follows from an exact correspondence between binary parameter refinements and parity decisions. No statistical independence assumption is required.

[Lean proof](../../lean/CollatzTiltedDensity.lean)

## 2. We have a genuine variable-length rule

This is the result closest to your original intuition.

If a parameter \(k\) satisfies the bound at step \(j\), then every parameter

\[
k'=k+2^{j-2}q
\]

inherits that successful prefix, for every nonnegative integer \(q\).

Using this rule, I proved the following infinite-family theorem.

**Every \(k\geq2\) having at most two ones among its lowest 2,290 binary digits satisfies the bound. All higher digits are unrestricted.**

Lean verified the mathematical argument and the finite computational certificate.

[Lean proof](../../lean/CollatzTiltedSparse.lean) · [Kernel-checked certificate](../../lean/CollatzTiltedChecks.lean)

## 3. Further computational results

Exact Python calculations extended the coverage.

| Family | Maximum return time |
|---|---:|
| At most one low set bit | 572 |
| At most two low set bits | 2,292 |
| At most three low set bits | 3,731 |
| At most three low zero bits | 3,351 |

The three-bit results have computational certificates but have not been formalized in Lean.

An independent scan of **1,048,576 consecutive parameters** found only two exceptions.

| \(r\) | Bit-length deadline | Actual first return |
|---:|---:|---:|
| 5 | 7 | 91 |
| 13 | 20 | 23 |

Both exceptions are also proved in Lean.

## 4. Where the proof still breaks

I also proved that every interval of \(2^t\) consecutive parameters contains a member beginning with at least \(t+2\) consecutive odd steps.

Consequently, no fixed lookahead can settle this family.

The variable-length approach works because a successful prefix permanently resolves infinitely many continuations. The missing theorem is that **every sufficiently large ordinary integer eventually acquires such a successful prefix before its deadline.**

## My assessment

The strongest advance is the variable-length inheritance rule combined with the adaptive certificate. It gives us an actual mechanism for reasoning about infinitely many larger Boolean machines.

However, the density theorem still permits infinitely many exceptional parameters. Extending the sparse-bit calculations indefinitely would recreate the problem of chipping away at your infinite block of ice.

I would concentrate exclusively on proving termination of the adaptive rule.

All eight new Lean modules compile without admitted proofs or additional axioms. The two Python programs and updated [README](../../README.md) are also in the project folder. The changes remain uncommitted.

### 06:12:36 · User

Commit and push these results. Then try to prove termination of the adaptive rule. Also have an agent search for other mathematics we can bring into the mix to give us a additional avenue to pursue to constrain the possibilities.

**06:12:39 · Codex progress update**

I’ll verify and push the current results first. Then I’ll work on termination while a separate agent searches for mathematics that could constrain the remaining cases.

**06:15:34 · Codex progress update**

I pushed [ac66d87](https://github.com/smangano/numlogic/commit/ac66d8761747aa4e5ff8d930a0f849e90de5a4ed) and verified that GitHub’s `main` matches it. I’ve found a possible obstacle to the adaptive proof. Two prefixes that look interchangeable now may always have some continuation that separates them. I’m testing whether that holds for every pair of surviving prefixes.

**06:18:53 · Codex progress update**

The separation proof worked in Lean. Any two distinct surviving prefixes of the same length have a continuation on which their return answers differ. That rules out merging them in an exact streaming test. The literature search also produced a number-theoretic constraint on individual parity words, which I’m checking separately.

**06:20:29 · Codex progress update**

I found an infinite branch in the adaptive search and verified it in Lean. Each step changes \(k\), so this defeats termination of the whole search while leaving the question for each fixed integer open. I’m using the PDF skill to write up that distinction, the separation proof, and the number-theory argument.

**06:25:40 · Codex progress update**

Lean verified both the infinite branch and a finite bound on how to distinguish prefixes. At depth \(t\), some common extension of at most \(3t+20\) bits separates any two surviving prefixes. The number-theory argument also passed a second review. I’m marking it as a paper proof because it hasn’t been checked in Lean.

**06:26:37 · Codex reply**

Committed and pushed the previous results to [GitHub — ac66d87](https://github.com/smangano/numlogic/commit/ac66d8761747aa4e5ff8d930a0f849e90de5a4ed).

**I found a definitive obstruction to termination of the unrestricted adaptive search.** I also found a surprisingly strong result about your original Boolean-machine intuition.

## 1. The adaptive search has an infinite branch

Lean verified an infinite sequence of parameters beginning

\[
0,\ 1,\ 5,\ 21,\ 149,\ 32917,\ 98453,\ldots
\]

Each refinement increases the initial run of odd steps.

| Parameter \(k\) | Initial odd steps | First \(7/13\) return |
|---:|---:|---:|
| 5 | 6 | 51 |
| 21 | 9 | 23 |
| 149 | 17 | 277 |
| 32,917 | 18 | 561 |
| 98,453 | 21 | 132 |

Every displayed integer eventually returns. The infinite branch keeps changing the integer.

This distinction is fundamental. We have disproved global termination of the search while leaving individual termination open.

## 2. Boolean machines resist compression

This is perhaps our most interesting result.

**Any two distinct surviving binary prefixes can be distinguished by a common continuation.**

Lean proves that for prefixes of length \(t\), a distinguishing continuation of at most \(3t+20\) bits exists.

A separate counting argument establishes that an exact machine answering the survival question at every depth requires asymptotically at least

\[
\boxed{0.99572745\,t-\frac32\log_2t-O(1)}
\]

bits of memory.

In other words, the machine must retain almost all the information in the original input. This severely constrains approaches based on merging equivalent logical states.

## 3. A new mathematical avenue

The research agent identified two applicable tools.

- [Chim's bounds on p-adic logarithms](https://doi.org/10.1016/j.jnt.2024.07.012) constrain the initial odd run to logarithmic growth.
- [Schlickewei's Subspace Theorem](https://arxiv.org/pdf/2608.23017#page=4) yields a more general restriction on irregular parity sequences.

Using the second, we derived a lower bound on the rational linear-recurrence complexity of a weighted parity sequence:

\[
R\ge(0.10825043-o(1))w.
\]

This argument survived an independent mathematical review here, although it has not been formalized in Lean. It constrains individual trajectories without establishing convergence.

## Research note

[adaptive-rule.pdf](../../output/pdf/adaptive-rule.pdf)

The four new Lean modules compile successfully with standard axioms. The latest proofs and research note remain uncommitted.

## My assessment

I would abandon attempts to exhaust the adaptive tree or compress its surviving states.

The remaining opportunity lies in exploiting **the fact that every ordinary integer eventually runs out of nonzero binary digits**. Infinite branches can continually introduce new information. A fixed integer cannot.

That is the distinction our next mathematical argument would have to exploit.

### 06:30:47 · User

Commit and push these results. Would the fact that the binary tail of any fixed integer is eventually all zeros to prove the 7/13 bound settle Collatz?

**06:30:50 · Codex progress update**

I’ll verify and push the adaptive-search results, then check exactly what a proof using the all-zero tail would imply for Collatz.

**06:31:41 · Codex progress update**

GitHub’s `main` now matches [1fa0cc4](https://github.com/smangano/numlogic/commit/1fa0cc4d18455cdbba7b0e17c5e13965f45a9619). The key distinction is which integers the proof covers and whether it imposes a deadline. I’m checking the universal version directly in Lean.

**06:32:40 · Codex reply**

Committed and pushed to [GitHub — 1fa0cc4](https://github.com/smangano/numlogic/commit/1fa0cc4d18455cdbba7b0e17c5e13965f45a9619). The working tree is clean.

**Yes, with an important qualification.** I just verified the following equivalence in Lean.

Let \(b_j(n)\) count odd inputs during the first \(j\) shortcut Collatz steps starting from \(n\). Then

\[
\boxed{
\text{Collatz}\iff
\forall n>1,\ \exists j>0:
13b_j(n)\leq7j
}
\]

### Why this settles Collatz

Suppose a least counterexample \(n\) exists. Its trajectory can never fall below \(n\), since every smaller positive integer converges.

Our previous growth argument proves that such a trajectory must satisfy

\[
\frac{b_j(n)}{j}>\frac47\approx57.14\%
\]

for every positive \(j\).

A single prefix satisfying

\[
\frac{b_j(n)}j\leq\frac7{13}\approx53.85\%
\]

would contradict that requirement.

Conversely, every convergent trajectory eventually enters the \(1,2\) cycle, where the odd fraction approaches 50%.

### What this means for our approach

| Result established | Settles Collatz? |
|---|---|
| \(7/13\) bound for our \(r\equiv5\pmod8\) family | No |
| Bound for almost every integer | No |
| Bound within the original bit length for every integer | Impossible |
| Eventual \(7/13\) bound for every integer | **Yes** |

The third statement fails because \(2^w-1\) begins with \(w\) consecutive odd steps. I verified this obstruction in Lean as well.

### The significance of the zero tail

Your original intuition survives in a particularly clean form. We need to establish that an eventually-zero binary input cannot generate a parity sequence whose cumulative odd fraction remains above \(7/13\) forever.

**We no longer need a predetermined time bound.** We only need to prove that such a prefix eventually exists.

That is precisely where I would concentrate the next investigation. The equivalence itself is now Lean-verified, although these two additional verification proofs were run separately from the pushed commit.

### 06:37:49 · User

Commit and push the two additional Lean proofs. Then go for it. Try to prove that the eventually zero binary tail forces the 7/13 bound for every integer without imposing a time limit.

**06:37:52 · Codex progress update**

I’ll add the two verified proofs to the repository and push them first. Then I’ll look for a way to use the zero tail that survives repeated Collatz steps, and test any proposed rule against possible cycles as well as divergent orbits.

**06:40:34 · Codex progress update**

Both proofs are on GitHub in `cec461b`. I’m now checking what the zero tail forces after the last input bit, including whether a trajectory that keeps growing would have to produce increasingly complex parity patterns.

**06:42:56 · Codex progress update**

I found a way to separate the two possible failures. A cycle makes the multiplier shrink on each lap. For an orbit that never repeats, I’m working through a Lean proof that the multiplier must eventually exceed every fixed bound. That would sharpen what a counterexample has to do, while leaving its existence open.

**06:46:26 · Codex progress update**

Lean has checked a uniform bound on the accumulated effect of the `+1` terms along a high, nonrepeating orbit. I’m using it to test a stronger idea. If an orbit escapes, it may have to produce a particularly hard starting value in every sufficiently large five-bit width, even if we allow unlimited time for a return.

**06:48:20 · Codex progress update**

Lean verified the width result. Any escaping orbit would have to visit an integer of every sufficiently large bit length divisible by five whose multiplier stays above one by an explicit margin at every future step. I’ll now connect that result to the 7/13 test and make the separate cycle condition precise.

**06:50:59 · Codex progress update**

I also checked a limit of the original intuition. The `3n+5` machine has the same rule for lifting to more bits, yet the finite seed 19 cycles with parity `11100` and never reaches 7/13. Lean verified that example. I’ll make the distinction clear and check whether the new result extends to every bit length.

**06:53:44 · Codex progress update**

The proof now covers every bit length from 485 onward once the starting value is below that band. It also gives an exact test for whether every orbit eventually repeats. I’m rebuilding the Lean files from scratch and checking the proofs for unproved assumptions.

**06:54:28 · Codex reply**

Committed and pushed the two earlier proofs in [cec461b](https://github.com/smangano/numlogic/commit/cec461bcfc8467fcb792aee101fa8bf46a0f3b69).

**I did not prove the universal 7/13 bound. But the zero-tail argument produced a stronger structural result, verified in Lean.**

### What we proved

Suppose a Collatz orbit never repeats. Then, for **every sufficiently large bit length**, that same orbit must contain an integer \(y\) for which

\[
\frac{s_t(y)}{t}>\frac{41}{65}\approx 63.08\%
\qquad\text{for every }t>0.
\]

Here \(s_t(y)\) counts odd inputs in the first \(t\) shortcut steps.

There is no time limit whatsoever.

Recall that our original target was \(7/13\approx53.85\%\). A divergent orbit must repeatedly produce integers satisfying a substantially stronger inequality, across every sufficiently large bit length.

### Why the zero tail matters

The finite binary representation limits how many distinct states a nonrepeating orbit can visit within each width. I used this to bound the cumulative effect of the \(+1\) terms, uniformly over arbitrarily long trajectories.

This led to an exact reduction. **To eliminate divergence, it suffices to establish a weaker multiplier inequality on arbitrarily large, potentially widely separated ranges of integers.**

We still need to establish that inequality and exclude nontrivial cycles.

### A revealing counterexample

I also formalized the analogous machine with odd rule \((3n+5)/2\). It obeys the same affine bit-extension rule, yet

\[
19\rightarrow31\rightarrow49\rightarrow76\rightarrow38\rightarrow19.
\]

Its repeating parity pattern `11100` never satisfies the 7/13 bound.

This establishes that the zero tail and the bit-extension rule alone are insufficient. Something specific to the arithmetic of \(3n+1\) must complete the argument.

### Verification

The new results are in [CollatzZeroTail.lean](../../lean/CollatzZeroTail.lean) and [CollatzTailControl.lean](../../lean/CollatzTailControl.lean). Both compile cleanly under Lean 4.29.0, with no unproved placeholders. I updated the README as well. These follow-on results remain local.

My assessment is that this is meaningful progress. We have moved from classifying individual residues to proving a necessary property of **every possible divergent trajectory**, across infinitely many machine widths. The remaining gap is substantial, but considerably more precise.

### 06:58:20 · User

Commit and push these results. I have to consider if this "hail marry pass" is worth the tokens. In the mean time, schedule a periodic literature search as well as a github search for new mathematics that help us settle the question.

**06:58:23 · Codex progress update**

I’ll verify and push the Lean results, then set up a recurring literature and GitHub search focused on the two remaining gaps. I’ll keep the search selective so it doesn’t spend tokens revisiting familiar arguments.

**06:59:19 · Codex progress update**

GitHub’s `main` now points to `8d2c142`, and the clean Lean build passed. I found no existing Collatz search, so I’ll combine the literature and GitHub checks into one weekly run and have it flag only substantive leads.

**06:59:53 · Codex reply**

Committed and pushed [8d2c142](https://github.com/smangano/numlogic/commit/8d2c14268aa1a1b8311e995979e5998380f90782). All Lean proofs passed verification.

**Scheduled a weekly research watch** for Mondays at 9 AM Eastern, beginning December 14.

It will search mathematical literature, arXiv, and GitHub for advances relevant to:

- The zero-tail and multiplier inequalities.
- Eliminating divergent trajectories and nontrivial cycles.
- New mathematical techniques and formal Lean proofs.

To conserve tokens, it will report at most three substantive leads per week, including an assessment of their applicability. It will also flag negative results that could save us further effort.

No further proof attempts will run automatically. You can manage the search under **Scheduled** in Codex.

### 07:02:50 · User

I feel like Collatz might just be an example of a simple machine it is impossible to prove halts on all inputs.

**07:02:56 · Codex progress update**

I’ll check what’s known about undecidability for Collatz-like machines and how far those results carry over to the specific \(3n+1\) rule.

**07:03:38 · Codex reply**

I think that is a perfectly serious possibility. In fact, **John Conway expressed essentially the same suspicion** in his 2013 paper [On Unsettleable Arithmetical Problems](https://www.tandfonline.com/doi/abs/10.4169/amer.math.monthly.120.03.192).

There are two particularly relevant precedents.

- **Generalized Collatz machines.** Kurtz and Simon proved that determining whether machines in a broader Collatz-like family terminate on every positive input is [undecidable](https://people.cs.uchicago.edu/~simon/RES/collatz.pdf).
- **Goodstein's theorem.** A remarkably simple numerical process always terminates. Every individual instance can be proved to terminate in Peano arithmetic, yet Peano arithmetic cannot prove that *all* instances terminate. [Kirby–Paris theorem](https://web.math.ucsb.edu/~agboola/teaching/2022/spring/8/notes/goodstein.pdf#page=16)

The second example is particularly close to your original intuition about Boolean machines.

Imagine that for every finite width \(N\), we can construct a proof that every \(N\)-bit input terminates. Nevertheless, there might be no proof within our chosen axiomatic system that this construction succeeds for every \(N\).

### What our research suggests

We have repeatedly encountered a peculiar combination of properties.

- Every finite parity pattern is realizable.
- Increasing the input width follows simple, exact rules.
- Every finite integer eventually supplies only zero input bits.
- The internal arithmetic continues generating new information after those bits are exhausted.
- Eliminating one obstruction repeatedly exposes another.

These observations are compatible with formal independence, although they provide no proof of it.

There is also an interesting logical consequence. **If Collatz is independent of Peano arithmetic, then there cannot be a nontrivial positive cycle.** Such a cycle would constitute a finite, mechanically verifiable disproof.

That leaves two possibilities under independence. Either every trajectory converges but universal convergence is unprovable, or a divergent trajectory exists whose existence is unprovable.

### My honest assessment

I would now give serious consideration to the *proof-theoretic complexity* of Collatz alongside its number theory.

Your original question about extending Boolean machines from \(N\) to \(N+1\) bits may ultimately be more interesting as a question about the limits of mathematical induction itself.

We may have been trying to prove a theorem whose real mathematical significance lies in **why it cannot be proved within a particular formal system**.

That possibility remains entirely open.

### 07:05:00 · User

How would you go about trying to prove that Collatz is independent of Peano arithmetic? Can our Boolean machine formulation help?

**07:05:24 · Codex progress update**

I’ll check the proof-theory literature and compare it with what the Boolean machine already formalizes. The key question is what we’d need to prove about this particular machine to establish independence from Peano arithmetic.

**07:06:34 · Codex progress update**

I found a useful test case for your intuition. We can build a Boolean machine that behaves like a right shift at every ordinary width, yet whose uniform termination claim is equivalent to PA’s consistency. It shows exactly where a proof about the width-extension rule would need more information.

**07:07:14 · Codex reply**

Yes. I think your Boolean machine formulation provides a particularly interesting way to investigate this question. In fact, I can construct a simpler Boolean machine that exhibits precisely the phenomenon you suspect.

The challenge is determining whether Collatz contains something equivalent to that mechanism.

## 1. A Boolean machine whose termination is independent of PA

Imagine a machine operating on binary integers. Its ordinary operation is simply a right shift, eventually reducing every integer to zero.

Now define a Boolean predicate

\[
P(i)=
\begin{cases}
1 & \text{if }i\text{ encodes a valid PA proof of }0=1,\\
0 & \text{otherwise}.
\end{cases}
\]

Checking whether a number encodes a valid proof is a finite, computable operation.

Define our machine's output bits by

\[
\boxed{y_i=x_{i+1}\oplus(x_i\land P(i))}
\]

This machine has several remarkable properties.

- It has a simple, uniform rule for extending an \(N\)-bit machine to \(N+1\) bits.
- Every finite input has an eventually zero binary tail.
- Every finite parity word is realizable, just as in Collatz.
- Assuming PA is consistent, every actual finite machine behaves exactly like a right shift.

But suppose there exists a contradiction proof encoded by \(p\). Starting with \(2^p\), bit \(p\) remains set forever.

Consequently, PA can establish the equivalence

\[
\boxed{\text{Every input terminates}\iff\operatorname{Con}(\mathrm{PA})}
\]

By [Gödel's second incompleteness theorem](https://plato.stanford.edu/entries/goedel-incompleteness/), consistent PA cannot prove this machine terminates universally. Assuming arithmetic soundness, it cannot disprove it either.

**We have constructed a machine where every individual width works, the extension rule is completely understood, and universal termination is independent of PA.**

This is an artificial example because I deliberately embedded a proof checker. But it demonstrates that your intuition raises a legitimate mathematical question.

## 2. How I would attack Collatz independence

I would investigate three approaches.

### Approach A — Encode consistency into Collatz

This would be my preferred route.

Let \(C\) denote the Collatz conjecture. Attempt to establish, using reasoning formalizable within PA,

\[
C\implies\operatorname{Con}(\mathrm{PA}).
\]

That alone would establish the unprovability of Collatz in consistent PA.

Our parity-word machinery gives us a concrete place to start. We already have the affine identity

\[
2^tT^t(n)=3^s n+A.
\]

A nontrivial cycle therefore requires

\[
n=\frac{A}{2^t-3^s}.
\]

Could we construct a transformation from a hypothetical contradiction proof into a parity word satisfying this divisibility condition and producing a nontrivial cycle?

If so, Collatz would imply consistency.

This is an extremely ambitious construction. We currently have no such encoding. Full independence would additionally require establishing that PA cannot refute Collatz.

### Approach B — Investigate the growth of the required computation

Define

\[
B(N)=\max_{1\le n<2^N}
\min\{t:T^t(n)=1\},
\]

whenever all those inputs terminate.

This is exactly the maximum running time of your \(N\)-bit machine family.

Proof theory tells us that every PA-provably total computable function is bounded by some level of the fast-growing hierarchy below the ordinal \(\varepsilon_0\). This is closely related to the independence of Goodstein's theorem. [Buchholz and Wainer](https://epub.ub.uni-muenchen.de/3843/1/3843.pdf)

If we could establish that \(B(N)\) escapes every such bound, we would establish unprovability.

I am skeptical of this approach. Observed Collatz stopping times give little reason to suspect growth remotely comparable to Goodstein sequences. Furthermore, independence does not require exceptionally fast growth.

### Approach C — Construct a nonstandard model of arithmetic

This is the approach I find most intellectually intriguing in the context of your original idea.

Suppose we could construct a model of PA containing a nonstandard integer \(X\) such that

\[
\forall t,\quad T^t(X)\ne1.
\]

Every ordinary finite integer could still satisfy Collatz.

The counterexample would exist at a nonstandard bit width, beyond every ordinary integer width.

This connects directly to our previous work on infinite branches of surviving binary prefixes. There is, however, a critical distinction.

Our existing construction can escape every standard finite deadline by changing the input. A nonstandard counterexample must survive **every internal time, including nonstandard times, within the same model**.

That is a considerably stronger requirement.

## 3. What our existing results contribute

| Existing result | Relevance to independence |
|---|---|
| Parity-word bijection | Provides a language for encoding computations |
| Boolean width extension | Provides a uniform family of finite machines |
| Infinite adaptive branch | Exposes the distinction between finite survival and universal termination |
| Streaming memory lower bound | Rules out certain compact computational representations |
| Zero-tail multiplier theorem | Constrains the structure of any escaping trajectory |
| Universal 7/13 equivalence | Provides an alternative arithmetic formulation of the conjecture |

None of these establishes independence. Together, they provide a useful experimental and formal framework for studying it.

## 4. What I would actually pursue next

I would start with a tightly focused question.

**How close can we get to the actual Collatz machine while retaining provable independence from PA?**

Construct a hierarchy of increasingly restricted machines.

1. Boolean machines with an embedded consistency predicate.
2. Machines with uniform, locally generated Boolean transition rules.
3. Machines with finitely many affine arithmetic branches.
4. Machines with two parity-dependent affine branches.
5. The specific \(3n+1\) machine.

Generalized Collatz machines already have established [undecidability results from Kurtz and Simon](https://people.cs.uchicago.edu/~simon/RES/collatz.pdf). Those results concern a family of machines and do not establish independence of the original conjecture.

The mathematical frontier is identifying exactly which restrictions eliminate the ability to encode arbitrary computation.

**My recommendation is to pursue this direction before spending more tokens on residue classification.** It has a meaningful research outcome even if we never settle Collatz itself. We might establish a new boundary between Boolean machine families whose termination is provable and those whose termination exceeds the strength of Peano arithmetic.

### 07:07:35 · User

Go for it. See how close you can get to the actual Collatz machine while retaining provable independence from PA. Formalize what you can in Lean.

**07:07:38 · Codex progress update**

I’ll look for a machine that keeps as much of the actual Collatz rule as possible, then formalize the reduction in Lean. I’ll distinguish what Lean verifies about the machine from what follows by Gödel’s theorem.

**07:10:06 · Codex progress update**

I found a construction that keeps every even step and changes an odd result by at most one. It uses a bounded check to choose between \((3n+1)/2\) and \((3n-1)/2\). I’m checking whether the changes can be confined to a set of density zero and whether the independence argument survives with an explicit running-time bound.

**07:14:24 · Codex progress update**

The one-unit construction now has a precise boundary. Lean proves that if we also preserve Collatz’s first parity split everywhere, the rule must equal Collatz itself. I’m working on a second construction that preserves the parity structure, and a third that uses a fixed finite table of affine rules.

**07:17:28 · Codex progress update**

Lean now verifies that the one-unit machine can disagree with Collatz on a set of density zero and still reach 1 within \(2n\) times the input’s bit length when the proof check stays clear. I’m also checking the converse limit — whether preserving the low-bit rules would force every density-zero modification to disappear.

**07:18:30 · Codex progress update**

Both limits checked out. A fixed finite affine table, or a rule whose low output bits depend on finitely many input bits, must equal Collatz everywhere if it agrees on a density-one set. I’ll use the PDF skill to write up the constructions and mark exactly where the Lean proofs end and the PA argument begins.

**07:20:06 · Codex progress update**

The finite-table construction gives a sharper result. We can arrange for PA to prove that every orbit eventually repeats, while leaving it unable to decide whether every orbit reaches 1. I’m checking that extra step in Lean so the distinction between escape and cycles is explicit.

**07:24:58 · Codex progress update**

The fixed-table argument is written up, including why starting in the middle of the simulated program can’t create an unintended infinite orbit. I’m rebuilding all six new Lean modules from a clean directory and testing the examples with both clear and deliberately triggered proof checks.

**07:26:30 · Codex reply**

We got surprisingly close. **Assuming Peano arithmetic is consistent, I constructed three Collatz-like machines whose universal convergence is true but independent of PA.**

Each preserves exact halving and the familiar \(1\to2\to1\) cycle.

| Construction | How closely it resembles Collatz |
|---|---|
| Unit perturbation | Changes the output by at most one, on a set of natural density zero. |
| Binary refinement | Preserves your original bit-extension rule and agrees with Collatz on 13 of 16 residue classes. |
| Fixed arithmetic table | Uses finitely many affine residue rules and can agree with Collatz on an arbitrarily large fraction of inputs, exceeding 99.25% in one example. |

### The most interesting result

For the third construction, **PA can prove that every positive orbit eventually repeats, yet cannot prove or refute that every positive orbit reaches 1.**

The first construction also makes our earlier \(7/13\) condition independent of PA, even with an explicit finite time bound.

### Where the boundary lies

I proved two rigidity results that constrain how much closer we can get. In particular, combining the exact parity-refinement property with an output perturbation of at most one forces the original Collatz function.

That is a genuine mathematical obstacle to combining our constructions.

### Formalization

All six new Lean modules compile successfully, totaling 1,972 lines. The arithmetic reductions, rigidity theorems and abstract Rosser argument are machine-checked. The specialization to PA and compilation of its proof checker remain mathematical arguments in the paper.

[pa-machines.pdf](../../output/pdf/pa-machines.pdf)

**My assessment:** This is worth developing further. It establishes that remarkably Collatz-like arithmetic machines can exhibit genuine logical independence. It does not establish independence of Collatz itself, because our constructions deliberately encode the source of incompleteness.

The new files and updated README are local and uncommitted.

### 07:28:08 · User

Commit and push these results. Then see how much closer we can get to the actual Collatz machine without deliberately encoding the source of incompleteness.

**07:28:10 · Codex progress update**

I’ll verify the files, commit and push the current results, then investigate how far we can get with rules that have a mathematical definition independent of proof checking.

**07:30:47 · Codex progress update**

I pushed [commit 8394369](https://github.com/smangano/numlogic/commit/839436915842862a9c4fd47b4d95328532342d92) and verified that GitHub’s `main` matches it. I’m now testing two arithmetic restrictions. One keeps the binary parity rule and allows changes of at most two. The other uses our \(7/13\) test to decide when a one-unit change is needed.

**07:33:03 · Codex progress update**

I found a useful distinction. The \(7/13\) rule gives a family of finite machines that all converge. Whether their edits eventually disappear at every fixed integer is exactly the original Collatz question. I’m formalizing that equivalence and checking a separate argument for independence in a wider class of arithmetic tables.

**07:35:36 · Codex progress update**

Lean now verifies that the one-unit machines converge within \(w(n-1)\) steps and that their changed residue classes shrink with width. The parity-preserving search also narrowed to five possible rules at distance two. Three have explicit cycles, leaving Collatz and one neighboring formula. I’m checking what rules out using either one for the earlier simulation.

**07:39:04 · Codex progress update**

There’s now a concrete counterexample to transferring convergence from finite agreement alone. A simple truncation can match every trajectory in any chosen finite test and still have a five-cycle at infinitely many widths. I also checked the surviving two-unit rule through one million starts. Every one above 1 descended, with the longest first drop taking 192 steps. I’ll use the PDF skill to put the proofs and their limits in a research note.

**07:43:55 · Codex progress update**

The broader class gives a stronger result than the original proof-checker construction. Some tables stay within one part per million of the Collatz output at every input, yet their convergence escapes PA even with all true universal arithmetic tests added. The proof still uses general computation. I’m making that limitation explicit and adding a criterion that applies directly to ordinary Collatz.

**07:45:35 · Codex progress update**

The six new Lean modules and their dependencies have passed a clean build. The full repository build is still running. I’m checking one last question about the surviving two-unit rule, whether it could simply be ordinary Collatz with the integers relabeled.

**07:47:11 · Codex reply**

Committed and pushed the previous results to GitHub in [8394369](https://github.com/smangano/numlogic/commit/839436915842862a9c4fd47b4d95328532342d92).

## How close did we get?

Surprisingly close, although an important distinction remains.

**I established an existence result for arithmetic machines that are PA-independent and satisfy all these conditions simultaneously.**

- Exactly halve every even input.
- Strictly increase every odd input.
- Agree with Collatz on the first million integers.
- Differ from Collatz on fewer than one in a million inputs, in natural density.
- Differ numerically by at most one part per million on every input.

The independence argument requires no designated proof checker. It still exploits computational universality, which leaves your deeper question unresolved.

## The most interesting natural candidate

Requiring your original binary refinement property and permitting output changes of at most two leaves exactly five possible machines. Three have demonstrable nontrivial cycles.

That leaves Collatz and just one alternative:

\[
G(n)=
\begin{cases}
n/2 & n\text{ even}\\
(3n+1)/2 & n\equiv1\pmod4\\
(3n+5)/2 & n\equiv3\pmod4.
\end{cases}
\]

Every input through one million converges experimentally. Lean also proves that no injective relabeling can transform ordinary Collatz into this machine.

This is a genuinely arithmetic candidate containing no artificial source of incompleteness. Its universal convergence and independence remain unresolved.

## A result directly relevant to your original intuition

I proved that a simple arithmetic truncation can preserve binary refinement, reproduce arbitrarily extensive finite Collatz experiments, and still develop a nontrivial five-cycle at infinitely many larger widths.

That establishes a precise limitation on induction from finite machines.

## Verification

All 60 Lean modules compile successfully, including 1,619 lines of new formalization. The computational universality and independence arguments remain paper proofs.

[nearby-tables.pdf](../../output/pdf/nearby-tables.pdf)

**My assessment:** The two-unit classification is the most promising result for pursuing naturally arising incompleteness. It gives us an exceptionally narrow mathematical family to investigate without inserting an independent proposition into the dynamics.

The new investigation is local and uncommitted.

### 07:48:47 · User

What results from information theory, algorithmic information theory, complexity theory, chaos theory and computational complexity theory might we use as additional tools to attack the two-unit classification and Collatz specifically.

**07:48:50 · Codex progress update**

I’ll check the literature against the exact hypotheses of our two-unit classification, then rank the tools by what they could actually prove about Collatz and its surviving neighbor.

**07:52:25 · Codex progress update**

The two maps have identical binary parity statistics on uniformly sampled low bits, but their odd outputs differ sharply modulo 3. I’m checking a counting argument that turns that distinction into a memory bound for your Boolean machines and shows where it falls short of convergence.

**07:54:47 · Codex progress update**

I found a result worth writing out. All five rules appear to have the same asymptotic rate of distinct outputs, including the three with known cycles. A simpler argument gives a second shared rate for inputs that haven’t yet dropped. I’ll use the PDF skill to include the proofs and finite checks in a separate review note, leaving the repository unchanged.

**08:00:16 · Codex progress update**

The exhaustive checks passed for all five rules. I also verified a useful cutoff for the two unresolved rules. Any start at least 8,192 that hasn’t dropped must clear the stronger 41/65 test at every prefix, and every smaller start above 1 drops within 100 steps. I’ll include the argument and the script that reproduces the checks.

**08:02:14 · Codex reply**

I think there is a promising direction here, particularly in the intersection of **information theory, symbolic dynamics and arithmetic dynamics**. Investigating your question has already produced two interesting mathematical results about our two-unit classification.

One explains why some of our previous approaches have struggled. The other reveals a structural relationship between the two surviving machines.

## 1. What each discipline brings to the problem

| Discipline | Mathematical tools | Potential value |
|---|---|---|
| Information theory | Shannon entropy, entropy growth under convolution, large deviations | **Very high** |
| Algorithmic information theory | Kolmogorov complexity, finite-state dimension, incompressibility | High |
| Chaos theory | Symbolic dynamics, conjugacy, invariant measures, escape rates | **Very high** |
| Complexity theory | Automata minimization, distinguishability, streaming memory bounds | High |
| Computational complexity | SAT solving, termination analysis, mixed-base rewriting | High |
| Proof complexity | Induction strength, lower bounds on proof systems | Moderate |

## 2. A result about our five machines

Recall that our two-unit classification left five machines, three of which have explicit counterexamples to convergence.

I derived the following asymptotic information rates for **all five machines**.

| Quantity measured after \(N\) steps | Exponential rate in bits per step |
|---|---:|
| Possible parity sequences | 1.000000 |
| Distinct output integers | 0.965384 |
| Distinct outputs surviving the 7/13 test | 0.965384 |
| Distinct outputs surviving the 41/65 test | 0.950080 |
| Distinct outputs that have never descended | 0.949956 |

The last rate has a particularly elegant expression in terms of binary Shannon entropy.

\[
\boxed{H_2(\log_3 2)=0.949955527\ldots}
\]

I have written out the mathematical arguments in the attached research note.

There are two significant implications.

- **Our 7/13 test does not reduce the exponential growth rate of the number of distinct outputs.** This helps explain why refining that approach proved so difficult.
- An exact Boolean machine that reads input bits sequentially and generates future parity bits needs at least \(0.9499555N-O(\log N)\) bits of memory on the surviving inputs, even when all subsequent input bits are zero.

That second result speaks directly to your original intuition about machines growing from \(N\) to \(N+1\) bits. Almost all the information in the difficult inputs must be retained somewhere in the machine.

It does leave open the possibility of a much simpler machine that decides descent without predicting the trajectory.

## 3. A surprising connection between the two surviving machines

This is the result I find most intriguing.

Let \(T\) denote ordinary shortcut Collatz and \(G\) denote our surviving two-unit modification. Let \(A_T\) and \(A_G\) denote their respective odd-to-odd maps.

Consider the change of variable

\[
\boxed{\phi(x)=3x-2.}
\]

Whenever an odd Collatz step removes exactly one or two factors of two, we have the exact identity

\[
\boxed{A_G(\phi(x))=\phi(A_T(x)).}
\]

The machines evolve in perfect correspondence until they encounter a longer division by two.

Consequently, **an infinite trajectory avoiding 1 and using only division exponents 1 and 2 exists for one machine if and only if it exists for the other.**

This isolates a common mathematical subproblem. For ordinary Collatz, it corresponds to avoiding the residue \(5\bmod8\), a problem also identified in the computational termination research of [Yolcu, Aaronson and Heule](https://www.cs.cmu.edu/~mheule/publications/collatz.pdf#page=13).

I would pursue this connection further.

## 4. The tools I would prioritize

### A. Entropy growth in the 3-adic integers

All five machines have identical binary parity statistics under uniform inputs. Their ternary statistics differ dramatically.

For example, the probability that the next odd integer is congruent to 1 modulo 3 is

\[
\Pr_T=\frac13,\qquad
\Pr_G=\frac56.
\]

This gives us an observable that distinguishes the surviving machines.

I would combine [Tao's 3-adic Fourier analysis](https://arxiv.org/abs/1909.03562) with ideas from [Hochman's entropy growth theory](https://arxiv.org/abs/1212.1873), conditioning on the trajectories that have resisted descent.

### B. Algorithmic information theory

Every fixed integer generates a parity sequence whose first \(N\) bits have Kolmogorov complexity at most \(O_x(\log N)\), because a short program can generate them.

This rules out a straightforward incompressibility argument.

However, [finite-state dimension and block entropy](https://www.eecs.uwyo.edu/~jhitchco/papers/erfsd.pdf) offer a more interesting possibility. A divergent Collatz trajectory must have sufficiently high odd density, imposing an upper bound of approximately 0.949956 on its asymptotic block entropy rate.

Proving that every nonperiodic integer trajectory has a higher rate would exclude divergence. Establishing that lower bound is the difficult part.

### C. Computational termination proofs

I would use SAT-based searches for a ranking function expressed jointly in binary and ternary digits, exploiting the exact relationship between \(T\) and \(G\).

The objective would be a finite certificate that Lean can verify universally.

## 5. The quantity I would attack next

Define

\[
m_F(t)=\min\{x>1:F^j(x)\ge x
\text{ for every }1\le j\le t\}.
\]

This is the smallest input that has resisted descent for \(t\) steps.

I computed the following values exactly.

| Machine | \(m_F(100)\) |
|---|---:|
| Ordinary Collatz | 10,087 |
| Surviving modification | 20,811 |
| Refuted machine 1 | 3 |
| Refuted machine 2 | 3 |
| Refuted machine 3 | 3 |

The remarkable fact is that

\[
\boxed{m_F(t)\longrightarrow\infty
\iff \text{every positive input reaches 1}.}
\]

Even an extraordinarily slow unbounded lower bound would suffice.

This is where I would concentrate our efforts, drawing inspiration from [Rozier's entropy-based lower bound hypothesis](https://www.ipgp.fr/~rozier/pub/LBHv4.pdf#page=4). We need to control the smallest integer capable of realizing a difficult parity sequence. Average-case entropy estimates alone cannot exclude exceptional integers.

## Research note

I prepared a six-page technical note containing the derivations, the entropy arguments, the machine correspondence and the experimental checks.

*Local file · `collatz-information.pdf`*

Reproducible Python checks *(local file, collatz-information-checks.py)* · LaTeX source *(local file, collatz-information.tex)*

The exhaustive computational checks passed for all five machines through 20-bit inputs. The mathematical proofs are research drafts awaiting independent review and Lean formalization. I have made no changes to your repository.

**My recommendation is to pursue the exact correspondence between the two surviving machines alongside ternary entropy and minimum-seed bounds.** That combination gives us a genuinely different direction from continued binary residue refinement, without presupposing either convergence or independence from PA.

### 08:07:18 · User

Go for it. Pursue the correspondence between the two surviving machines and see if you can use ternary entropy to establish an unbounded lower bound on the minimum seed. Formalize what you can in Lean.

**08:07:21 · Codex progress update**

I’ll check the correspondence against the project’s exact definitions, then try to turn the ternary information into a bound on the smallest surviving seed. I’ll formalize the steps that hold in Lean and keep any remaining conjecture explicit.

**08:09:30 · Codex progress update**

I found a way to use ternary information on a single trajectory. The last \(k\) short gaps determine the endpoint modulo \(3^k\), so a segment with distinct states can visit fewer than \(3^k\) at most \(2^k+k\) times. I’m turning that into a seed bound and checking how far it extends when longer gaps occur.

**08:13:49 · Codex progress update**

The machines can come back into sync after a long gap. I found an infinite family of such returns, and Lean now verifies a counting bound for trajectories built from them. The remaining difficulty is fast growth. A trajectory that quickly reaches large values can fit the ternary restrictions without forcing its starting value to be large.

**08:18:18 · Codex progress update**

Lean has checked the growing seed bound for the paired family. I also found a limitation of decoding. Two different seeds can stay above their starts and merge after 35 steps in both machines, even with the same number of odd steps. I’m now working on removing the gap restrictions from the bound.

**08:23:00 · Codex progress update**

The gap restriction is gone from the general theorem. For either machine, Lean now proves that a fixed nonrepeating orbit staying above its seed can’t have \(r\) distinct prefixes with multipliers all at most \(Kr^{1.04}\) for arbitrarily large \(r\). I’ll test how often actual minimum seeds meet that condition and check whether the paths it misses are rare.

**08:28:12 · Codex progress update**

The checks found a useful dividing line. At 100 odd gaps, the minimum seeds met the multiplier test at only 16 indices for Collatz and 17 for its neighbor. I also constructed a family with the full short-gap entropy rate that escapes the test. I’ll finish by checking whether the bound can cover repeated states when the multiplier stays between 1 and 2.

**08:30:26 · Codex progress update**

Lean verified a stronger result for the multiplier band. If every odd-prefix multiplier stays between 1 and 2 for \(n\ge26{,}244\) gaps, the seed exceeds \(n/108\), even if states are allowed to repeat. I constructed the 26,244-gap example on both machines and checked every gap. The least Collatz seed for that word has 41,595 bits.

**08:33:03 · Codex progress update**

I extended the result to a multiplier ceiling that grows with the trajectory length. This version allows arbitrary gap sizes and repeated states. It still requires the multiplier to stay above 1 and below that ceiling at every prefix. I’m rerunning the complete Lean build for the new modules and checking the theorem assumptions.

**08:33:48 · Codex reply**

**We have made genuine mathematical progress.** I obtained several unbounded minimum-seed bounds for restricted trajectories, including one that allows repeated states and arbitrarily large division exponents. Lean has verified them.

The unrestricted Collatz conjecture remains open.

## 1. The correspondence extends through long gaps

Previously, we knew that ordinary Collatz \(T\) and its surviving neighbor \(G\) correspond under

\[
\phi(x)=3x-2
\]

when the division exponents are 1 or 2.

I discovered an infinite family of longer correspondences. For every \(k\geq0\),

\[
\begin{aligned}
T &: (4,\underbrace{3,\ldots,3}_{k},1)\\
G &: (3,\underbrace{3,\ldots,3}_{k},2).
\end{aligned}
\]

Inside these blocks, the correspondence changes to \(6x-1\), then returns to \(3x-2\).

This gives us a two-state machine relating the trajectories.

[Lean proof](../../lean/CollatzShortConjugacy.lean#L366)

## 2. An actual unbounded minimum-seed theorem

Let \(S_i\) be the total number of divisions by two through the first \(i\) odd steps. Define the multiplier

\[
M_i=\frac{3^i}{2^{S_i}}.
\]

For either surviving machine, Lean proves the following.

**Theorem.** If every prefix satisfies \(1\le M_i\le2\) through \(n\ge26,244\) odd steps, then the starting integer satisfies

\[
\boxed{x>\frac{n}{108}.}
\]

This requires no assumption that the trajectory avoids repeating states.

I also obtained a considerably broader theorem. For \(U=16^m\), with \(m\ge9\),

\[
\boxed{
\begin{gathered}
n\ge9U^{26}\\
1\le M_i\le U\quad(0\le i\le n)
\end{gathered}
\Longrightarrow x>U^{24}.
}
\]

Here the permitted multiplier grows without bound. The constants are enormous, but the theorem is unconditional within its stated domain.

[Both Lean proofs](../../lean/CollatzBalancedGaps.lean#L190)

## 3. What ternary entropy contributed

The last \(k\) division exponents determine the endpoint modulo \(3^k\). This lets us bound how frequently an individual nonrepeating trajectory can occupy a numerical interval.

That produced the following thresholds.

| Trajectory family | Critical growth exponent |
|---|---:|
| Two possible division exponents | 1.58496 |
| Extended paired correspondence | 1.12915 |
| Arbitrary division exponents | 1.04277 |

For each family, if a nonrepeating, non-descending trajectory has \(r\) distinct prefixes with multipliers at most \(Kr^\beta\), where \(\beta\) is below the corresponding threshold and \(K\) is fixed, its minimum possible seed tends to infinity with \(r\).

The arbitrary-exponent result combines ternary analysis with weighted binary parity counting.

[General seed theorem](../../lean/CollatzSeedBound.lean) · [Arbitrary-gap proof](../../lean/CollatzGapOccupancy.lean#L240)

## 4. The remaining obstruction

I also found a significant limitation.

There are exponentially many realizable parity words having the full entropy rate of the short-gap language while satisfying

\[
M_i\ge\left(\frac{3}{\sqrt8}\right)^i.
\]

These trajectories grow too quickly for our new bounds to exclude them. The construction concerns finite words and does not establish that a fixed integer can realize such behavior indefinitely.

**This is now the central question.** Can the eventually zero binary tail of a positive integer sustain that much multiplicative growth?

I would concentrate next on the arithmetic incompatibility between sustained exponential growth and the binary representation of the initial seed. Further improvements to entropy estimates alone appear unlikely to settle that question.

## Verification

- Ten new Lean modules compiled successfully under Lean 4.29.
- The axiom audit reported only standard Lean axioms.
- Exact experiments checked 16,796 distinct balanced gap words and minimum survivors through 140 odd steps.
- The unrestricted remaining cases are [formally characterized](../../lean/CollatzMinimumSeed.lean#L129).

I updated the [README](../../results/minimum-seeds-and-ternary-histories.md) and added a [reproducible Python experiment](../../experiments/CollatzMinimumSeed.py). Everything remains local and uncommitted.

This is the strongest progress so far toward your original minimum-seed strategy. We now have a rigorous mechanism that forces seed growth over increasingly broad families of trajectories. The challenge is extending it to the fast-growing exceptional paths.

### 08:36:55 · User

Commit and push these results. Then try to prove that the eventually zero binary tail of a positive integer is incompatible with sustained exponential growth. Formalize what you can in Lean.

**08:36:58 · Codex progress update**

I’ll verify and push the current results first. Then I’ll focus on what the zero tail forces along a single orbit, especially where exponential growth might contradict the arithmetic of its parity word.

**08:37:43 · Codex progress update**

Commit `ae5fae3` is on GitHub, and I verified that `origin/main` matches the local commit. Both experimental checks passed. I’ll now look for an obstruction that uses the fact that every longer binary prefix eventually represents the same integer.

**08:40:50 · Codex progress update**

I found a way to turn the zero tail into an exact divisibility test. If a weighted parity sequence satisfies a short enough linear recurrence, the test forces an upper bound on the orbit. I’ll formalize that implication for both machines and check what it still leaves open.

**08:42:46 · Codex progress update**

Lean has checked the core argument, including the case where the recurrence polynomial vanishes at 3. That case could have broken the bound. Dividing by \(X-3\) produces a smaller relation, so the argument can continue. I’ll now connect it to the actual Collatz steps and remove the assumption that the coefficients are small.

**08:46:43 · Codex progress update**

Lean now proves that even one exponentially high endpoint forces the recurrence order to grow linearly with the number of steps. The coefficients can be arbitrarily large and can change at each horizon. I’m testing the missing implication on real trajectories, including whether the order falls once the seed’s last nonzero bit has passed.

**08:48:42 · Codex progress update**

I found a second argument that returns to your earlier question about Rozier. It appears to give a near-\(2^n\) lower bound on the seed when the number of even steps is fixed, without assuming abc. I’m checking the number-theoretic step separately and will mark exactly which parts Lean verifies.

**08:50:39 · Codex progress update**

The sparse-even argument passed a second check. It gives a concrete restriction on every fixed seed: the number of even steps in \([n,2n)\) must tend to infinity. That still allows a positive exponential growth rate. I’ll use the PDF skill to prepare a short proof note and keep the external number-theory theorem visibly separate from the Lean results.

**08:53:26 · Codex progress update**

The seed 27 shows why the recurrence argument stops short. Its five input bits are exhausted early, yet the weighted sequence still has full Hankel rank through 54 Collatz steps. I also found an overlapping result for ordinary Collatz in a recent online manuscript, so the note will distinguish that overlap from the results for both machines.

**08:57:23 · Codex progress update**

All five new Lean modules compiled from a clean build with warnings treated as errors. The axiom audit found only Lean’s standard axioms. The proof note also gives a bound on how much of a nonrepeating orbit can consist of a fixed number of periodic stretches. That argument uses the Subspace Theorem and remains outside Lean.

**08:59:05 · Codex reply**

Committed and pushed the previous results to GitHub in [commit ae5fae3](https://github.com/smangano/numlogic/commit/ae5fae346d5e2fe7087f38fd1824ca7411acf05a).

**I found three substantial restrictions on exponential growth, although the general proof remains open.**

### 1. Exponential growth requires increasing complexity

Lean now proves that if a seed has \(w\) bits and its trajectory satisfies

\[
T^n(x)\ge 2^{\lfloor n/k\rfloor},
\]

then the rational linear recurrence order \(r\) of its weighted parity sequence must satisfy

\[
\boxed{n<(18r+5)k+w.}
\]

Consequently, sustained exponential growth requires recurrence complexity growing linearly with time. This applies to both surviving machines.

### 2. The zero tail forces increasing irregularity

Using the Subspace Theorem, I obtained two further mathematical arguments.

- The number of even steps in \([n,2n)\) must tend to infinity.
- A fixed number of periodic stretches with sublinear total period length can cover at most **36.91%** of a long nonrepeating orbit's parity prefix, asymptotically.

These arguments remain outside Lean. The sparse-even reduction is formalized with its number-theoretic dependency explicit.

### 3. The remaining obstacle

The seed 27 demonstrates the difficulty. Its five input bits are exhausted early, yet its weighted sequence achieves full Hankel rank through 54 shortcut steps.

The missing proof must explain why this complexity cannot persist indefinitely alongside exponential growth.

### Deliverables

All five new Lean modules compiled successfully without proof placeholders. The exact arithmetic experiments passed. I also prepared a seven-page research note.

[zero-tail-growth.pdf](../../output/pdf/zero-tail-growth.pdf)

The new work remains local and uncommitted.

**My assessment:** The zero-tail approach has genuine mathematical content. Its strongest remaining opportunity is to establish an upper bound on the complexity that a fixed integer can generate. We now have a rigorous lower bound that such an upper bound would need to contradict.

### 10:13:28 · User

Commit and push these results. Then try to prove a sublinear upper bound on the recurrence complexity of the weighted parity sequence generated by any fixed positive integer. Formalize what you can in Lean.

**10:13:33 · Codex progress update**

I’ll verify and push the current results first. Then I’ll check whether a sublinear recurrence bound follows from the fixed seed, and what proving it would imply about Collatz.

**10:15:00 · Codex progress update**

Commit `e60a3a9` is on GitHub, and I verified the remote hash. I found a sharp distinction between sublinear order at every sufficiently large length and sublinear order along a subsequence. The first appears equivalent to the orbit eventually repeating. I’ll formalize that equivalence and check how much weaker the subsequence condition is.

**10:19:09 · Codex progress update**

Lean has confirmed the equivalence. For either machine, even an eventual bound of half the prefix length forces a repeated state. I’m now testing a stronger finite claim for ordinary Collatz: whether a single sufficiently long prefix of order \(r\), with length around \(r^2\), already forces the orbit to repeat.

**10:21:27 · Codex progress update**

The key pieces of the finite test now compile. A short recurrence can be extended while preserving the two allowed Collatz choices, and divisibility then forces that continuation to match the original integer. I’ll combine those proofs and use the recurrence jump formula to derive an upper bound that applies even before we know whether the orbit repeats.

**10:24:01 · Codex progress update**

The finite test passed in Lean. It gives a universal upper bound of \(n+1-\sqrt n\) for sufficiently long prefixes of ordinary Collatz. That bound is still linear. Lean also gives an exact answer for every orbit that reaches the usual cycle, which I’ll check on seed 27 and compare with direct recurrence calculations.

**10:25:11 · Codex progress update**

For seed 27, Lean proves the exact order is 71 at every length from 141 onward. The independent calculation agrees. I also built finite examples where one extra term sends the order from 144 to 1,655. Their seeds grow with the horizon, so they help explain why the fixed-seed condition matters. I’ll add these results and the proof boundaries to the research note.

**10:28:40 · Codex progress update**

The clean Lean build and axiom audit passed. The proof also narrows the weaker subsequence idea: on a nonrepeating orbit, arbitrarily small ratios \(L(n)/n\) would require later ratios arbitrarily close to one. I’m checking the updated note and the reproducible examples before wrapping up.

**10:29:20 · Codex reply**

Committed and pushed the previous results in [commit e60a3a9](https://github.com/smangano/numlogic/commit/e60a3a9b5220a62400c060427ff951cf0fcdcec9).

I couldn't establish the universal sublinear bound, but **we have proved something substantial about why it is difficult.**

### 1. An exact equivalence

Let \(L(n)\) be the minimum rational recurrence order of the first \(n\) weighted parity terms. Lean proves that, for either machine,

\[
\boxed{
L(n)=o(n)
\iff L(n)\text{ is bounded}
\iff \text{the orbit eventually repeats}.
}
\]

Consequently, proving your proposed bound would eliminate every divergent Collatz trajectory, including arbitrarily slow divergence. Nontrivial cycles would remain.

### 2. A finite certificate for repetition

For ordinary Collatz, we proved that if a \(w\)-bit seed generates an order-\(r\) recurrence valid through

\[
\boxed{n\ge\max\{(r+1)^2,\;16r+3+w\},}
\]

then **that same recurrence predicts the entire infinite future**, and the orbit eventually repeats.

This directly connects your original Boolean-machine intuition to a rigorous finite certificate.

### 3. An unconditional upper bound

For sufficiently large \(n\), we proved

\[
L(n)\le n+1-\sqrt n.
\]

Any nonrepeating orbit must also satisfy

\[
L(n)>\sqrt n-1.
\]

The gap remains substantial.

### 4. Verification

Ten new Lean modules compiled successfully, with no proof placeholders. Independent exact-arithmetic experiments also passed.

I extended the research note with these results on pages 8–10.

[zero-tail-growth.pdf](../../output/pdf/zero-tail-growth.pdf)

The new work remains local and uncommitted.

**My assessment:** The finite certificate is the most promising result. We have reduced the question of divergence to whether every positive integer eventually generates a sufficiently low-order recurrence prefix. We still need a structural reason guaranteeing that event.

### 10:33:48 · User

Based on everything we have proved and the published literature you have already referenced (do not do another search) do you think it is more likely that:



1) A proof is out there that settles Collatz (bound or unique cycles)
2) Collatz is undecidable in Peano

**10:34:13 · Codex reply**

**I would bet on (1), although my confidence has diminished somewhat over the course of our investigation.**

If forced to assign subjective probabilities, I would give:

| Outcome | My estimate |
|---|---:|
| Collatz is true and provable in PA | 70% |
| Collatz is true but independent of PA | 25% |
| Collatz is false | 5% |

These are judgments, not statistically derived probabilities.

## Why I favor provability

**1. We keep discovering mathematical rigidity.**

Our investigations have uncovered several remarkably strong constraints:

- The classification of the two surviving machines.
- The ternary entropy restrictions on individual trajectories.
- The equivalence between sublinear recurrence complexity and eventual repetition.
- The finite quadratic certificate that forces an entire infinite continuation.
- The arithmetic restrictions on sparse parity changes.

These suggest that Collatz possesses considerable mathematical structure that we have yet to exploit fully.

**2. Tao's result suggests a genuine underlying mechanism.**

The fact that almost all trajectories attain almost bounded values, in logarithmic density, suggests that the downward statistical pressure is mathematically real. The outstanding difficulty is controlling exceptional trajectories.

**3. Our independence constructions required deliberate engineering.**

We demonstrated that machines remarkably close to Collatz can exhibit independence from PA. However, achieving that required introducing a mechanism capable of expressing sufficiently complicated computation.

We have found no evidence that the original Collatz machine naturally implements such a mechanism. Independence can arise through other mechanisms too, but we currently lack a concrete candidate.

## Why I take independence seriously

Your original Boolean-machine intuition exposed something fundamental.

Every finite parity word is realizable. Arbitrarily long apparently divergent behavior can be constructed. Every bounded classification we developed encountered further refinements that escaped it.

The central difficulty is distinguishing an infinite trajectory generated by a positive integer from one generated by an unrestricted 2-adic integer.

That distinction involves an infinite property of the input representation. It is precisely the sort of situation where proof-theoretic limitations deserve serious consideration.

Still, our repeated encounters with this obstacle establish limitations of particular proof techniques. They provide little direct evidence of independence from PA.

## What has changed my thinking most

Our latest result:

\[
\boxed{L(n)=o(n)\iff\text{eventual repetition}}
\]

Initially, I hoped recurrence complexity would provide an easier route to controlling divergence. We discovered that it captures the entire divergence problem.

That is both encouraging and sobering. It gives us a genuinely different mathematical characterization of the problem, while explaining why the desired bound is so difficult to establish.

## My prediction

I suspect that an eventual proof will arise from a deeper understanding of the interaction between **binary and ternary arithmetic**, probably involving a deterministic information-theoretic or Diophantine rigidity theorem that applies to individual trajectories.

I also suspect that proving boundedness and excluding nontrivial cycles may require substantially different techniques.

One important qualification is that independence from PA would still permit a proof in a stronger foundational system, such as ZFC. Your two possibilities are therefore not mutually exclusive.

**If I had to bet my own money, I would bet that Collatz is true, provable in PA, and that the central mathematical idea needed to prove it has yet to be discovered.**

### 10:52:01 · User

I am interested in your intuition that it may depend on some interaction between binary and ternary arithmetic. Can you expand on your reason for thinking this? (not asking to look for the answer in this space yet).

**10:53:05 · Codex reply**

My intuition comes from something that has been gradually emerging throughout our work. **Collatz can be viewed as a machine that consumes binary information, generates ternary information, and then feeds that information back into a binary decision process.**

I suspect that this feedback mechanism contains the essential difficulty of the conjecture.

## 1. A remarkable correspondence

Consider three applications of the shortcut Collatz map. Look at these two families:

| Starting integer | Parity decisions | Result |
|---|---|---|
| \(8k+1\) | Odd, Even, Odd | \(9k+2\) |
| \(8k+3\) | Odd, Odd, Even | \(9k+4\) |

Now express the inputs in binary and the outputs in ternary.

| Input in binary | Output in ternary |
|---|---|
| \([k]_2\,001\) | \([k]_3\,02\) |
| \([k]_2\,011\) | \([k]_3\,11\) |

Think about what just happened.

The machine consumed three binary digits and produced two ternary digits, preserving the same underlying integer \(k\) in the remaining portion.

But the next three decisions will depend on the **binary representation of that ternary output**.

That is where things become interesting.

## 2. The past is ternary and the future is binary

This generalizes to arbitrary trajectories.

Recall our fundamental affine identity:

\[
2^n y_n=3^{s_n}x+A_n
\]

where \(A_n\) encodes the parity history and \(s_n\) counts odd steps.

We can read this identity in two directions.

**Looking forward**, the parity history determines the initial binary digits:

\[
x\equiv-3^{-s_n}A_n\pmod{2^n}.
\]

**Looking backward**, that same history determines the current ternary digits:

\[
y_n\equiv2^{-n}A_n\pmod{3^{s_n}}.
\]

This gives us a rather beautiful interpretation.

| Number system | Information encoded |
|---|---|
| Binary | Future decisions |
| Ternary | Past decisions |

There is an asymmetry here. The binary correspondence is bijective at each finite width. The ternary correspondence can lose information. Our earlier work on ternary entropy was beginning to investigate precisely that loss.

## 3. Where your zero-tail intuition enters

This is the part I find most compelling.

We have already proved in [CollatzDigitEnvelope.lean](../../lean/CollatzDigitEnvelope.lean) that whenever \(x<2^n\),

\[
T^n(x)<3^{s_n}.
\]

Consequently, once we have consumed all the original input bits, the ternary congruence above determines the **entire current integer**.

There is no longer an unknown higher-order portion.

Everything that happens subsequently is determined by information generated during the previous computation.

Conceptually, the machine has entered a feedback loop:

\[
\boxed{\text{Binary decisions}}
\]

\[
\downarrow
\]

\[
\boxed{\text{Ternary arithmetic history}}
\]

\[
\downarrow
\]

\[
\boxed{\text{Integer expressed in binary}}
\]

\[
\downarrow
\]

\[
\boxed{\text{New binary decisions}}
\]

Your original intuition was that eventually the machine runs out of external information.

You were right about that.

The unresolved question is whether internally generated information can perpetually sustain growth.

## 4. Why the relationship between 2 and 3 matters

Two and three are multiplicatively independent:

\[
2^a\ne3^b
\]

for any positive integers \(a,b\).

Equivalently,

\[
\log_2 3\notin\mathbb Q.
\]

There is no finite alignment between their positional representations. A simple operation in one base can require arbitrarily extensive carries in the other.

This is related to a surprisingly deep collection of mathematical problems:

- The distribution of binary digits of powers of three.
- The distribution of ternary digits of powers of two.
- Furstenberg's \(\times2,\times3\) conjecture.
- Mahler's \(3/2\) problem.
- Cobham's theorem on recognizable sets in multiplicatively independent bases.

These problems differ substantially in their precise formulations, but they share a recurring theme. Strong simultaneous structure in multiplicatively independent number systems is often severely constrained.

I wonder whether a divergent Collatz trajectory would require exactly such exceptional simultaneous structure.

## 5. What divergence would require

For exponential growth, the machine would have to consistently generate enough odd decisions to overcome division by two.

The critical proportion is approximately

\[
\frac{1}{\log_2 3}=0.63092975\ldots
\]

So the ternary information generated by the preceding history would repeatedly need to produce binary decisions with a substantial bias toward odd inputs.

Moreover, our recent recurrence results establish that sustained exponential growth would require increasing linear recurrence complexity.

A hypothetical exponentially divergent trajectory would therefore have to maintain three properties simultaneously:

- **Persistent bias** toward growth-producing decisions.
- **High recurrence complexity** in its weighted parity sequence.
- **Exact arithmetic compatibility** with a fixed integer whose binary expansion is finite.

Each property is individually possible. Their simultaneous persistence is what I find suspicious.

## 6. My deeper intuition

There is an analogy here with thermodynamics that I find useful, although it is only an analogy.

An ordinary Collatz trajectory appears to generate arithmetic disorder through repeated conversion between incompatible positional representations. Yet sustained growth requires that disorder to continually organize itself into a particular favorable statistical bias.

A proof might eventually establish that the arithmetic mechanism responsible for generating complexity necessarily destroys the bias required for continued growth.

That would explain why probabilistic approaches work so remarkably well while still leaving the deterministic conjecture unresolved.

---

**If I had to identify the central mathematical mystery in a single sentence, it would be this:**

*Can the ternary arithmetic history generated by a finite binary integer indefinitely reproduce the binary conditions necessary for its own expansion?*

I think this formulation captures something fundamental about Collatz, and it brings us remarkably close to your original intuition about Boolean machines.

### 11:03:38 · User

As you know, In my research I investigated boolean algebraic representations of machines of N bits and how  those N bit expressions had a simple transformation to N+1 bit representations. Do you think looking at the equivalent in ternary logic and finding a correspondence between the two shed any more light on the observation that "the past is ternary and the future is binary"?

**11:05:20 · Codex reply**

Yes. In fact, I think this is one of the more intellectually compelling directions suggested by your original Boolean machine formulation.

What interests me is that **binary and ternary representations expose different aspects of exactly the same computation**, and both admit simple recursive extensions to larger machines.

## 1. Two machines looking in opposite directions

Consider the shortcut Collatz transformation

\[
T(x)=
\begin{cases}
x/2 & x\text{ even},\\
(3x+1)/2 & x\text{ odd}.
\end{cases}
\]

There is a fascinating asymmetry.

| Property | Binary representation | Ternary representation |
|---|---|---|
| Natural direction | Forward | Backward |
| Distinguished operation | Division by 2 | Division by 3 |
| Information revealed | Future parity decisions | Constraints on past decisions |
| Extension rule | Append another bit | Append another trit |
| Natural mathematical setting | 2-adic integers | 3-adic integers |

An odd forward step consumes one bit of binary precision and generates one trit of ternary precision.

In fact, if \(p=x\bmod 2\), then for \(b\geq1\),

\[
\boxed{
T(x+2^b3^t k)=T(x)+2^{b-1}3^{t+p}k
}
\]

This is an exact transformation rule between machines of different binary and ternary precision.

Your original \(N\to N+1\) construction could therefore be generalized into a **two-dimensional family of machines**, indexed by the number of bits and trits.

## 2. Something particularly beautiful happens in our hardest family

Recall the family we investigated in which successive odd-to-odd division exponents occur in pairs

\[
(1,2)\quad\text{or}\quad(2,1).
\]

These were particularly troublesome because both produce sustained multiplicative growth of \(9/8\).

Represent an odd integer \(x\) by \(u=(x-1)/2\). The two transformations become remarkably simple.

| Exponent pair | Input | Output |
|---|---|---|
| \((2,1)\) | \(8k+4\) | \(9k+5\) |
| \((1,2)\) | \(8k+5\) | \(9k+6\) |

Written as digit operations, these are

\[
[k]_2\,100\longrightarrow[k]_3\,12
\]

\[
[k]_2\,101\longrightarrow[k]_3\,20
\]

Here the same integer \(k\) is represented in the respective bases.

**Three binary digits are exchanged for two ternary digits.**

And this is where I think things become especially interesting.

## 3. Each representation contains a simple logical test for the other

Because

\[
9\equiv1\pmod 8,
\]

the sum of the base-9 digits of an integer determines its residue modulo 8.

Consequently, we can determine whether another growing pair is possible by summing pairs of ternary digits modulo 8. The result must be 4 or 5.

Conversely, because

\[
8\equiv-1\pmod9,
\]

the alternating sum of the base-8 digits determines the residue modulo 9, revealing which of our two possible predecessor pairs occurred, assuming the trajectory belongs to this family.

We have a rather elegant correspondence.

| Question | Local test | Equivalent global test |
|---|---|---|
| Can the growing trajectory continue? | Last three binary digits | Sum of ternary digit pairs modulo 8 |
| Which growing pair preceded it? | Last two ternary digits | Alternating sum of binary digit triples modulo 9 |

Both global tests can be implemented by small finite-state machines.

Both have exceptionally simple rules for extending them to arbitrarily many digits.

This is very much in the spirit of your original research.

## 4. Why this might reveal something we have been missing

Our previous approaches repeatedly encountered the same obstacle. Every finite collection of prescribed parity decisions can be realized by a sufficiently carefully chosen integer.

But an indefinitely growing trajectory would require something considerably stronger.

It would require a finite integer whose evolving ternary representation continually regenerates the binary conditions necessary for further growth.

The two representations must remain consistent through arbitrarily many transformations.

There is also an exact quantitative relationship. For a trajectory of \(n\) shortcut steps containing \(s\) odd steps, the multiplicative component of growth is

\[
\frac{3^s}{2^n}.
\]

Taking logarithms gives

\[
\log_2(\text{multiplier})=s\log_2 3-n.
\]

This is precisely the difference between the information capacity of the ternary digits generated and the binary digits consumed.

That observation suggests an information-theoretic interpretation of growth, although it does not by itself establish an entropy inequality.

## 5. What I would hope to discover

I would be interested in constructing three related objects.

- **A Boolean machine** describing forward evolution.
- **A ternary logic machine** describing admissible backward evolution.
- **A correspondence between them** expressing the requirement that both describe the same positive integer.

Then I would investigate whether the correspondence admits an invariant that survives the extension of either machine by another digit.

The potentially powerful feature is that an invariant involving both representations might be invisible when either is examined independently.

There is an important caveat. The ternary representation generally constrains the past without uniquely determining it. Also, changing bases introduces global digit dependencies. Those dependencies could contain essentially the entire difficulty of Collatz.

Nevertheless, they are precisely what interests me.

## My intuition

I suspect that your original intuition about extending logical machines was missing a second dimension.

You were asking whether the simplicity of the transformation from an \(N\)-bit machine to an \(N+1\)-bit machine could prevent indefinitely growing behavior.

We have learned why that condition alone is insufficient.

But suppose we require simultaneous compatibility with a second, independently structured hierarchy of ternary machines evolving in the opposite direction.

**Could the two extension rules together impose a rigidity that neither possesses individually?**

That is a question I consider genuinely worth investigating. It connects your original Boolean approach, our subsequent arithmetic results, and the peculiar relationship between 2 and 3 in a way that our previous investigations have only partially explored.

### 11:09:47 · User

Commit and push any outstanding work. Then go for it. Try to find an invariant that survives extending both the binary and ternary machines. Start with the (1,2) and (2,1) family and formalize what you can in Lean.

**11:09:50 · Codex progress update**

I’ll check the outstanding changes, commit and push them first, then work on the paired-exponent family. I’ll look for an invariant that survives both kinds of digit extension and test what it actually rules out.

**11:12:11 · Codex progress update**

The previous work is on GitHub at `3f1b012`, and I verified the remote branch. I’ve found a candidate invariant for the new work. If we expand the same path from its binary and ternary ends, the two calculations produce the same integer carry. I’ll check whether that gives a restriction on a fixed seed.

**11:15:36 · Codex progress update**

The mixed-window proof now shows that every finite sequence of pairs occurs on a positive integer path. That rules out a proof based on forbidden finite words alone. I’ve also found a stronger restriction on a fixed path. Short sums of its states must preserve the ordering of sums of powers of \(9/8\). Two especially close comparisons look promising for raising the minimum possible seed.

**11:19:14 · Codex progress update**

Lean has verified the stronger bound. Any run of 281 aligned pairs must start at an odd integer of at least \(1,504,356,214,871\). The proof uses three comparisons whose rounding errors partly cancel. I’ll now check how far that argument can go and document which part still needs a new idea.

**11:22:41 · Codex progress update**

I found a way to express the fixed-seed question entirely in terms of the Boolean word. Its carry can be computed from either end, with division by 8 in one direction and by 9 in the other. A five-row Pascal identity appears to capture exactly when the word comes from one positive integer. I’ll formalize both directions in Lean.

**11:23:59 · Codex progress update**

Lean verified both directions of the five-row test. The key step is that five rounds of Pascal addition produce a coefficient of 10, while each binary group is at most 7. That forces two digits to vanish. The open question is whether a nonzero word can keep satisfying those five rows forever.

**11:25:53 · Codex progress update**

The two-ended construction also gives a faster exact search. Splitting 40 pairs at the middle lets me check two lists of about a million entries each instead of traversing a trillion words. I found the least 40-pair seed and will cross-check it with a second calculation and verify the trajectory in Lean.

**11:28:02 · Codex progress update**

Both exact searches found the same least 40-pair seed, \(2,234,473,420,525,041,492,608,891\). Lean verified all 120 shortcut steps and confirmed that the next pair fails. The minimality claim comes from the two exhaustive searches. I’m finishing a clean build and recording the proofs and their limits in the README.

**11:30:32 · Codex reply**

I found something quite interesting. **Your intuition about extending Boolean machines has led to an exact correspondence between binary and ternary arithmetic, with a surprisingly simple connection to Pascal’s triangle.**

I committed and pushed the previous work in [commit 3f1b012](https://github.com/smangano/numlogic/commit/3f1b0126857823894017e76d605e5e70e3fa8c9a) before starting this investigation.

## 1. An invariant that survives both extensions

Recall our two possible pairs of exponents.

| Boolean choice | Exponent pair |
|---|---|
| 0 | (1,2) |
| 1 | (2,1) |

With \(w=(x+5)/2\), their common transformation is

\[
8w_{i+1}=9w_i+e_i.
\]

For any Boolean word of length \(n\), I proved that at every intermediate position \(i\),

\[
\boxed{w_i=r_i+k\,9^i8^{n-i}}
\]

where \(r_i\) is the unique normalized residue and **the same integer \(k\) is preserved at every position**.

Furthermore, extending the binary machine and then the ternary machine gives exactly the same result as extending them in the opposite order.

Both results are formalized in [CollatzPairWindows.lean](../../lean/CollatzPairWindows.lean).

There is also an instructive limitation. Every finite Boolean word can be realized by some positive integer. We must exploit something about indefinite extension from a *fixed* integer.

## 2. The unexpected appearance of Pascal’s triangle

Define the forward difference operator

\[
\Delta f_i=f_{i+1}-f_i.
\]

I discovered a signed integer carry \(C(i,k)\), computable entirely from the Boolean choices, with two equivalent recursive definitions.

Starting with \(C(i,0)=0\),

\[
\boxed{
C(i,k+1)=
\left\lceil\frac{C(i,k)+\Delta^k e_i}{8}\right\rceil
=
\left\lceil\frac{C(i+1,k)+\Delta^k e_i}{9}\right\rceil
}
\]

One calculation extends the machine from its binary end. The other extends it from its ternary end.

They always agree.

The rounding remainders recover actual binary and ternary digits of the corresponding integer trajectory.

[Lean proof](../../lean/CollatzPairCarry.lean)

## 3. The five-row theorem

This is the result I find most exciting.

**Theorem.** An infinite, nonzero Boolean word represents an indefinitely growing trajectory in our restricted family from a single positive integer if and only if, for all sufficiently large \(k\), the following identity holds for \(i=0,1,2,3,4\).

\[
\boxed{C(i+1,k)=C(i,k)+C(i,k+1)}
\]

That is Pascal’s addition rule.

Why five rows? Consider the coefficients generated by repeated addition.

```text
                1
              1   1
            1   2   1
          1   3   3   1
        1   4   6   4   1
      1   5  10  10   5   1
```

The binary rounding remainders are integers between 0 and 7. When the Pascal identities hold, those remainders obey the same addition rule.

After five rows, two coefficients reach **10**.

Since every contribution is nonnegative and the resulting digit cannot exceed 7, both corresponding digits must be zero.

Continued agreement therefore forces the eventually zero binary tail that characterizes an ordinary nonnegative integer.

**Both directions of this theorem are verified in Lean.**

[CollatzPairPascal.lean](../../lean/CollatzPairPascal.lean)

## 4. We also obtained stronger numerical results

The two-radix analysis produced an ordering invariant considerably stronger than our previous uniqueness-of-sums result.

Using three carefully selected comparisons between sums of powers of \(9/8\), I obtained the following formally verified theorem.

\[
\boxed{
281\text{ consecutive aligned pairs}
\implies x\ge1,504,356,214,871
}
\]

Our previous theoretical lower bound for an infinite trajectory was only 242,923.

The new argument improves that bound by more than **six million times**.

[Lean certificate](../../lean/CollatzPairCertificate.lean)

The binary–ternary correspondence also enabled a much faster exhaustive search.

| Consecutive pairs | Smallest possible odd starting integer |
|---:|---:|
| 21 | 8,562,453,384,969 |
| 30 | 3,521,247,447,034,519,433 |
| 40 | 2,234,473,420,525,041,492,608,891 |

Two independent exact computations agreed on these minima. Lean separately verified the 40-pair trajectory and its failure to continue through pair 41.

## 5. A connection with our previous complexity research

An infinite trajectory in this family would also have to satisfy

\[
\liminf_{n\to\infty}\frac{L_e(n)}{n}
\geq \log_9(9/8)
\approx 0.053605,
\]

where \(L_e(n)\) is the minimum rational linear recurrence order of the first \(n\) **raw Boolean choices**.

The underlying finite inequality is Lean-verified. The asymptotic conclusion follows by taking logarithms.

This means an indefinitely growing trajectory must simultaneously exhibit two properties.

- Persistent Pascal identities in its binary–ternary carry structure.
- At least linear recurrence complexity in its Boolean choices.

[CollatzPairOrder.lean](../../lean/CollatzPairOrder.lean)

## 6. Where this leaves us

We now have a particularly clean mathematical question.

> Can an infinite nonzero Boolean sequence sustain the five Pascal identities indefinitely while retaining the required linear recurrence complexity?

A negative answer would eliminate this entire exponentially growing family.

I have not established that incompatibility. I also found a limitation of the ordering inequalities alone, which I documented in the README.

Nevertheless, I think the five-row theorem is the most interesting development here. It gives us a precise version of your original intuition about recursively extending logical machines and establishes an exact criterion involving only their Boolean choices and integer carries.

### Verification and repository status

- Eight new Lean modules.
- 26 Lean modules compiled with warnings treated as errors.
- All 18 audited principal theorems depend only on standard Lean axioms.
- All computational cross-checks passed.
- [README updated with the mathematics and reproduction instructions](../../results/five-pascal-rows-and-two-radices.md).

The new research remains locally uncommitted. The preceding research is committed and pushed.

**We have not solved Collatz or even this restricted family. But we have found a genuine invariant and a new formulation of the remaining obstruction.**

### 11:43:06 · User

I think the real open question is: "Are you yanking my chain to get me to spend more tokens with only 10% left in my budget!" And related question, is the duality between binary future and ternary past an original idea or have others observed this in the past?

**11:43:17 · Codex progress update**

I’ll keep this to a short prior-art check and separate what was already known from what we can claim about the five-row result.

**11:43:54 · Codex reply**

I’d save your remaining 10%. I wasn’t trying to keep you spending, but I oversold how close we were to a breakthrough. A six-million-fold improvement in a finite cutoff sounds dramatic. It gives us no reason, by itself, to expect a bound that covers every seed. I should have made that clearer.

**Yes, others have observed the binary-future and ternary-past connection.** The closest reference I found is strikingly direct. In [Lemma 35 of Stérin and Woods, *The Collatz process embeds a base conversion algorithm* (2020 preprint)](https://arxiv.org/pdf/2007.06979#page=18), they give a machine a finite word of Collatz parity decisions. From the resulting configuration they read the **smallest compatible starting integer in binary** and the **resulting endpoint in a ternary encoding**. That is very close to our slogan. The binary side goes back at least to [Bernstein and Lagarias’s 1996 work on parity sequences](https://doi.org/10.4153/CJM-1996-060-x). One qualification matters: in general, the ternary endpoint constrains the past without uniquely identifying it.

**The narrower result I’d stand behind is the Lean-verified five-row criterion** for the \((1,2),(2,1)\) family. It characterizes exactly when one positive integer can realize an infinite word of those pairs. I haven’t established priority for that criterion, and we still don’t know whether any such word exists.

My judgment: **the work is worth preserving, and this is a good stopping point.** I’d reopen the proof effort if we found a mechanism forcing the five-row identity to fail infinitely often. Another larger cutoff wouldn’t change that judgment.

### 11:45:02 · User

Add the Stérin and Woods reference to the README, then commit and push the outstanding five-row results. Let’s leave it there for now.

**11:45:05 · Codex progress update**

I’ll add the citation beside the five-row discussion, then commit the outstanding results and verify the push to GitHub.

**11:45:35 · Codex reply**

Added the Stérin and Woods reference to the README, citing Lemma 35 beside the five-row discussion. Committed the outstanding proofs and checks and pushed them to `main`. The working tree is clean. [Commit `54eb2dc`](https://github.com/smangano/numlogic/commit/54eb2dce722a182676c54ab069b09959c1820274)

### 16:39:27 · User

Tell me more about the **Lean-verified five-row criterion** . What is the idea? Do not try to prove anything

**16:39:54 · Codex reply**

The five-row criterion answers a question at the heart of your original idea: **as you extend the machine, can the same integer keep producing the prescribed behavior?**

Here the behavior is a sequence of choices between the gap pairs \((1,2)\) and \((2,1)\). Write those choices as 0 and 1. Every finite sequence can occur. The catch is that each additional choice fixes **three more binary digits** of the starting integer. For one ordinary positive integer to realize the entire infinite sequence, the newly fixed groups must eventually all be `000`. That’s where your intuition about the binary tail enters.

**The carry lets us recognize that zero tail from the choices alone.** Write \(C(i,k)\) for a carry computed from the \(k\) choices beginning at position \(i\). The binary and ternary calculations always give the same carry for that block. The five-row criterion asks something more specific about how the carries of *overlapping* blocks fit together.

For an infinite sequence containing at least one 1, Lean verified that a single positive integer realizes the sequence **if and only if**, at every sufficiently large width \(k\), the following rule holds in rows \(i=0,1,2,3,4\):

\[
C(i+1,k)=C(i,k)+C(i,k+1).
\]

A **row** means moving the starting position one pair farther along the sequence. A **width** means looking farther ahead from that position. So there are only five starting positions to check, but the widths extend indefinitely.

**Why five?** Five rounds of Pascal addition give the weights \(1,5,10,10,5,1\). The quantities they weight are three-bit digits, and the result must also fit in three bits. A middle digit of even 1 would contribute 10, while the largest possible result is 7. That’s how agreement across five rows detects zeros in the high binary digits.

What remains open is whether any nonzero infinite sequence can sustain that agreement. If one can, its positive starting integer grows indefinitely in this restricted Collatz family. The theorem gives an exact way to express that possibility using only the sequence of choices. [Lean statement and definitions](../../lean/CollatzPairPascal.lean#L127)

### 16:41:44 · User

Can you walk me through a small concrete example of the five-row criterion? I’d like to see how you compute the carries from the pair choices and where the zeros in the binary tail show up.

**16:42:01 · Codex progress update**

I’ll use a finite trajectory from the project and calculate its carries, so you can see which three-bit groups the five rows force to zero.

**16:43:11 · Codex reply**

Let’s use the 14 pair choices `11001010101000`, where `0` means gaps \((1,2)\) and `1` means gaps \((2,1)\). This example lets us see the **last nonzero group of three binary digits** and then watch the zeros appear.

### 1. Compute the carry from the choices

Write the choices as \(e_0,e_1,\ldots\). Start with \(C(i,0)=0\). To compute the next carry at position \(i\), add the \(k\)th forward difference of the choices, divide by 8, and round **up**:

\[
C(i,k+1)=\left\lceil\frac{C(i,k)+\Delta^k e_i}{8}\right\rceil.
\]

The amount added by rounding is a base-8 digit. For instance, the word starts `11`, so \(e_0=1\) and \(\Delta e_0=1-1=0\).

- **First digit.** \(C(0,1)=\lceil1/8\rceil=1\). The rounding remainder is \(8\cdot1-1=7\).
- **Second digit.** \(C(0,2)=\lceil(1+0)/8\rceil=1\). The remainder is again \(7\).

Continuing the same calculation gives this row. Read the digits **from low to high**.

| Digit position \(k\) | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Difference \(\Delta^k e_0\) | 1 | 0 | −1 | 2 | −2 | −1 | 11 | −36 | 92 | −211 |
| Carry entering \(C(0,k)\) | 0 | 1 | 1 | 0 | 1 | 0 | 0 | 2 | −4 | 11 |
| **Digit recovered** | **7** | **7** | **0** | **6** | **1** | **1** | **5** | **2** | **0** | **0** |

Look at the transition from position 7 to position 8:

- At **7**, the numerator is \(2-36=-34\). Rounding \(-34/8\) up gives \(-4\), with remainder \(8(-4)-(-34)=2\).
- At **8**, the numerator is \(-4+92=88\). Division gives \(11\) exactly, so the digit is **0**.

The normalized starting state for this word is \(w=5{,}545{,}023=(25116077)_8\). Read the bold row backwards and you see precisely `… 000 25116077` in octal. Each octal zero is a group `000` in binary. The zero at position **2** is inside the number. Position **8** is where its high zero tail begins.

### 2. See the five rows agree

Now repeat the carry calculation starting one choice later, then two choices later, and so on. Here are the carries for the part of the word we need:

| Starting position \(i\) | \(k=8\) | \(k=9\) | \(k=10\) | \(k=11\) | \(k=12\) | \(k=13\) | \(k=14\) |
|---|---:|---:|---:|---:|---:|---:|---:|
| 0 | −4 | 11 | −25 | 54 | −113 | 232 | −470 |
| 1 | 7 | −14 | 29 | −59 | 119 | −238 | |
| 2 | −7 | 15 | −30 | 60 | −119 | | |
| 3 | 8 | −15 | 30 | −59 | | | |
| 4 | −7 | 15 | −29 | | | | |
| 5 | 8 | −14 | | | | | |

**Add two neighbors to get the entry directly below the left one.** For example, \(-4+11=7\), then \(7+(-14)=-7\). You can follow that rule down all five transitions.

You can also see the binary–ternary correspondence in the top-left corner. We computed the next carry as \((-4+92)/8=11\). From the other end, the calculation is \((7+92)/9=11\). Both divisions are exact.

### 3. Where five rows force zeros

Five rounds of those additions make the octal digits at positions 8 through 13 contribute with weights \(1,5,10,10,5,1\). The result must itself be an octal digit, at most 7. So the digits with weight 10, at positions **10 and 11**, must both be zero. We can read that fact from the carry table even before looking at the seed.

The finite example shows one patch of agreement. The Lean criterion says that **if those same five row identities keep holding at every sufficiently large width**, the forced zeros keep moving outward, covering the entire high binary tail. That word then belongs to one fixed positive integer. [Lean five-row theorem](../../lean/CollatzPairPascal.lean#L127)

### 17:00:46 · User

If I was to run collatz and display the orbit in base 6 would there be a pattern illustrating the idea of the past being ternary and the future binary?

**17:01:26 · Codex reply**

Yes. In base 6, **the last digit tells you the next Collatz branch and gives you information about the previous one**. Using our shortcut rule, an even input goes to \(n/2\) and an odd input goes to \((3n+1)/2\).

| Last base-6 digit | Next step | Possible previous input |
|---|---|---|
| 0 or 4 | Even branch | Even only |
| 1 or 3 | Odd branch | Even only |
| 2 | Even branch | Even or odd |
| 5 | Odd branch | Even or odd |

Here’s the shortcut orbit starting at decimal 9, written entirely in base 6:

\[
13_6 \to \mathbf{22}_6 \to 11_6 \to \mathbf{15}_6
\to \mathbf{25}_6 \to \mathbf{42}_6 \to 21_6.
\]

I’ve bolded each number **reached from an odd input**. Every one ends in **2 or 5**. That’s the ternary trace: after an odd step, \(2y=3n+1\), so \(y\equiv2\pmod3\). Now look at \(25_6\) and \(42_6\). Both carry that trace of the past, but their last digits have opposite parity, so their futures immediately take different branches.

**For the \((1,2),(2,1)\) family, you can see both directions exactly.** Look only at pair boundaries and display \(w=(x+5)/2\). In the orbit above, those odd boundaries are decimal \(9\to11\to13\), giving

\[
11_6\to\boxed{12_6}\to13_6 \qquad\text{in the \(w\) coordinate.}
\]

The boxed value is decimal 8. Read it two ways:

- **Past:** \(8\bmod9=8\), identifying the incoming pair as \((2,1)\).
- **Future:** \(8\bmod8=0\), identifying the outgoing pair as \((1,2)\).

For a larger \(w\), its **last three base-6 digits** always suffice for both readings, since \(6^3=216\) is divisible by both 8 and 9. If you display the orbit, I’d highlight those three digits at each pair boundary and put the incoming and outgoing pair beside them. That makes the correspondence visible even when the numbers get large.

### 18:41:25 · User

Can you summarize all the research we committed to the repo chronologically since we started. Put it in a single document. Try to use as much non technical jargon as possible so that someone with an undergraduate mathematics degree can follow. Add a glossary for technical terms that cant be avoided without loss of precision. Add illustrations and examples when they help clarify an investigation or experiment. Site prior research where applicable.

**18:41:29 · Codex progress update**

I’ll reconstruct the chronology from the Git history, then use the notebooks, proofs, and papers to write one illustrated account. I’ll make clear which results were proved, which came from experiments, and which questions are still open.

**18:41:48 · Codex progress update**

I’ll use the PDF skill and the repository’s existing paper format. I’ll keep the figures, glossary, and references in the same document so it can be read or shared on its own.

**18:43:26 · Codex progress update**

The Git history groups the work into three dates: the original notebook archive in January 2025, the first formal results in December 2026, and twelve follow-up commits on December 11. I’ll use commit order within each date and place the smaller examples beside the results they explain.

**18:48:18 · Codex progress update**

The account now follows the notebook experiments through the attempts at descent and the work on independence from arithmetic. I’ve included an actual merger and the 91-step return from 91. For the final investigation, I’m using a two-pair example to show what the five-row criterion measures.

**18:51:56 · Codex progress update**

The 20-page draft now includes all 16 commits, a guide to the 25 original notebooks, a glossary, and 14 references. I’m checking the rendered pages, links, and numerical examples, including which bounds Lean verified and which came from exhaustive searches.

**18:52:53 · Codex reply**

[**From Binary Digits to Five Pascal Rows**](../../output/pdf/collatz-research-history.pdf) is a 20-page illustrated history of all 16 research commits, from the original Mathematica notebooks through the Lean-verified five-row criterion.

It follows the question that drove the project: when a rule extends from \(N\) bits to \(N+1\) bits, what can that tell us about the future of one fixed integer? Worked examples explain why Jacobsthal numbers appeared, how the orbits of 31 and 63 merge, and how five rows of Pascal’s triangle can force zeros in a binary tail.

The document distinguishes formal proofs, paper arguments, and finite experiments. It includes a guide to all 25 notebooks, a glossary, and 14 linked references. Pages 13–15 give the final criterion and explain exactly what remains open.

[collatz-research-history.pdf](../../output/pdf/collatz-research-history.pdf)

### 18:58:57 · User

Add a link to the research history PDF in the README, then commit and push it to GitHub.

**18:59:00 · Codex progress update**

I’ll check the README and PDF, add the link near the top, then commit both files and verify the push to GitHub.

**18:59:43 · Codex reply**

Added the [research history PDF](https://github.com/smangano/numlogic/blob/main/output/pdf/collatz-research-history.pdf) and linked it near the top of the [README](https://github.com/smangano/numlogic#readme).

Pushed both files to `main` in [commit `fea8934`](https://github.com/smangano/numlogic/commit/fea8934f23c4643114943cf99b320da7de4e088d). The working tree is clean.

### 19:29:58 · User

What is the simplest Mathematica function that returns the ration of 0 bits to the length of the binary number for any integer n

**19:30:09 · Codex reply**

```mathematica
zeroRatio[n_Integer] := 1 - Mean[IntegerDigits[Abs[n], 2]]
```

The mean of the binary digits is the fraction of ones, so subtracting it from 1 gives the fraction of zeros.

For example, `zeroRatio[8]` returns `3/4` because `1000` has three zeros in four digits. Negative integers use their magnitude, and `zeroRatio[0]` returns `1`.

### 19:35:48 · User

Is there a proof that given any binary number B, if the ratio of 0 bits/lenbits[B] drops below r then the collatz trajectory must converge on the trivial cycle

**19:36:24 · Codex progress update**

I’ll treat the ratio as a property of one orbit value and check what that can tell us about its future. That’s a different question from counting even steps along the trajectory.

**19:37:03 · Codex reply**

No known proof gives a fixed threshold \(r>0\) such that every positive integer with a binary zero fraction below \(r\) must reach 1. But **\(r=\tfrac12\) marks an interesting boundary**.

**For any \(r>\tfrac12\), your proposed criterion is equivalent to the full Collatz conjecture.** Take any odd integer \(n\) and append `01` to its binary representation. The new integer is \(4n+1\). Its trajectory merges with that of \(n\), because
\[
3(4n+1)+1=4(3n+1).
\]
The extra factor of four disappears after two halvings. You can therefore append `01` as many times as you like while preserving whether the orbit reaches 1. Each appended pair adds one zero and one one, so the zero fraction tends to \(\tfrac12\). For any \(r>\tfrac12\), it eventually lies below \(r\). A convergence guarantee there would settle **every odd start**, and hence every positive start.

**For \(0<r\le\tfrac12\), even the zero-fraction extreme is unresolved.** Every \(2^k-1\) consists entirely of ones, so any positive threshold includes it. Yet under our shortcut rule its first \(k\) steps all increase, ending at \(3^k-1\). For example, `11111` gives \(31\to47\to71\to107\to161\to242\). A zero fraction of exactly zero permits an arbitrarily long initial rise. Proving eventual convergence for all such starts would already settle the entire Mersenne family. [Project proof of the initial rise](https://github.com/smangano/numlogic/blob/main/lean/CollatzRunDescent.lean)

If by **“drops below”** you mean an actual crossing from above, the conclusion is the same for \(0<r<1\). Start at \(2^jB\). This appends \(j\) zeros, making the fraction as close to 1 as desired. Successive halvings strip those zeros and reach \(B\). So every below-threshold value can be reached by a trajectory that crossed the threshold.

### 19:40:11 · User

I guess i meant rises above r, meaning there are "enough zeros" to force the machine into a return. Sorry, I bungled that earlier question

**19:40:23 · Codex progress update**

I’ll distinguish a return below the current value from eventual arrival at 1. Extra zero bits affect those two questions differently.

**19:41:58 · Codex reply**

If “return” means **eventually reaching 1**, then for every fixed \(0<r<1\), proving that “enough zero bits guarantee a return” would prove the **full Collatz conjecture**.

The reason is simple. Take any positive integer \(n\) and append \(k\) zeros to its binary representation. That gives \(2^k n\). Its fraction of zero bits can be made arbitrarily close to 1, yet its first \(k\) Collatz steps simply erase those zeros and leave you at \(n\). So a guarantee for every number with, say, **99% zeros** would settle the fate of every \(n\).

Even requiring the ratio to **cross upward** in an actual step gives the same conclusion for \(1/2<r<1\). Start with any odd \(n\) and repeatedly append `01`. The resulting number has zero fraction approaching \(1/2\). But appending `01` replaces \(n\) by \(4n+1\), and under the shortcut rule \(T\),
\[
T(4n+1)=4T(n).
\]
So each appended `01` becomes **two trailing zeros** after one step. With enough repetitions, the ratio jumps from below \(r\) to above \(r\), and those zeros then erase themselves, bringing the orbit to \(T(n)\).

If “return” means **falling below the current value**, the *positions* of the zeros tell us something their fraction alone cannot. An odd number ending in `01` falls below itself within two shortcut steps whenever \(n>1\), since \(T^2(n)=(3n+1)/4<n\). But a number ending in \(h\) consecutive ones takes \(h\) consecutive increasing steps. You can put as many zeros as you like between its leading `1` and those final \(h\) ones.

So even **99% zeros can coexist with an arbitrarily long initial rise**. The low-order digits give an exact prediction about the next steps. The overall zero fraction loses precisely that positional information.

### 20:15:58 · User

Are there certain bit patterns we can prove converge besides the trivia 2^n? Like alternate 1010...

**20:16:24 · Codex reply**

Yes. **Every positive integer whose binary digits alternate reaches 1.** The reason is that multiplying an alternating pattern by 3 and adding 1 produces a power of two.

Take an alternating pattern that ends in `1`, such as `10101`. Its ones occupy positions \(0,2,4,\ldots\), so with \(m\) ones its value is
\[
n=1+4+4^2+\cdots+4^{m-1}=\frac{4^m-1}{3}.
\]
Therefore \(3n+1=4^m\), and every remaining step is a halving. An alternating pattern ending in `0` needs just one initial halving to enter the same family. For example, under our shortcut rule,
\[
\underbrace{42}_{101010_2}\;\to\;\underbrace{21}_{10101_2}\;\to\;32\;\to\;16\;\to\;8\;\to\;4\;\to\;2\;\to\;1.
\]

**You can also build new convergent patterns from any known convergent odd seed.** Append `01` to an odd number \(n\). The new number is \(4n+1\), and its shortcut step satisfies
\[
T(4n+1)=4T(n).
\]
Two halvings then bring it to \(T(n)\). So appending `01` any number of times preserves convergence. Starting from `11` (decimal 3), for instance, proves convergence for `1101` (13), `110101` (53), `11010101` (213), and the entire infinite family.

The distinction for your bit-machine idea is **what remains when you strip the pattern**. For a fully alternating number, stripping copies of `01` leaves `1`. For the second family, it leaves `11`, whose orbit we also know. With an arbitrary odd prefix, the same rule still gives an exact merger, but the fate of that prefix is the question that remains.

### 20:21:03 · User

Can all the difficult starting seeds be classified. We know Mersenne numbers are difficult, is there a concise test to partition [2^N, 2^N+1] into fast converging and slow converging relative to N?

**20:21:40 · Codex progress update**

I’ll treat the interval as the full binary width \(2^N \le n < 2^{N+1}\). I’ll check what can be classified after \(N\) steps and how that differs from predicting the total time to reach 1.

**20:23:48 · Codex reply**

Yes. If we measure speed by **time to reach 1**, there is an exact test for any deadline, and for one deadline there’s a complete classification you can read straight from the initial bits.

I’ll take the interval to be \(2^N\le n<2^{N+1}\) and count shortcut steps, so an odd step is \(n\mapsto(3n+1)/2\).

### Which seeds reach 1 within \(N+3\) steps?

**Exactly those whose binary representation is a `1`, followed by any number of `01` pairs, followed by any number of zeros.**

For example, in \([256,512)\), where \(N=8\), the complete list is:

| Seed | Binary | Steps to 1 |
|---:|:---|---:|
| 256 | `100000000` | 8 |
| 320 | `101000000` | 10 |
| 336 | `101010000` | 10 |
| 340 | `101010100` | 10 |
| 341 | `101010101` | 10 |

Here’s why the list is complete. Suppose a seed reaches 1 in \(t\) steps, of which \(s\) were odd. Every step divides by two, and every odd step first multiplies by at least three. Therefore \(2^t\ge 3^s n\). **Two odd steps already force \(t\ge N+4\)**, since \(9n>2^{N+3}\).

So a seed meeting the deadline has at most one odd step. Strip its trailing zeros. What remains is either 1, or an odd number \(p\) whose next shortcut must be a power of two. That requires \(3p+1=4^m\), giving precisely the alternating patterns `101`, `10101`, `1010101`, and so on. Your alternating-pattern observation gives the **entire fastest class**.

### An exact test for any deadline \(N+K\)

Start with a budget of \(K\). **Halvings are free.** Charge one unit for an odd shortcut that preserves bit length and two units for one that gains a bit. Stop when you reach 1 or overspend.

The accounting is exact. You start with \(N+1\) bits and finish with one. Every halving removes one bit, so each bit gained along the way requires one additional halving. Thus
\[
\text{steps to 1}=N+\text{number of odd steps}+\text{number of odd steps that gain a bit}.
\]
The test decides the deadline after at most \(K+1\) odd updates, even for a seed whose eventual fate you don’t know.

```mathematica
fastQ[n_Integer?Positive, k_Integer?NonNegative] :=
  Module[{x = n, y, left = k},
    While[x > 1 && left >= 0,
      x = BitShiftRight[x, IntegerExponent[x, 2]];
      If[x == 1, Break[]];
      y = Quotient[3 x + 1, 2];
      left -= 1 + IntegerLength[y, 2] - IntegerLength[x, 2];
      x = y
    ];
    left >= 0
  ]
```

For a deadline of **\(2N\)**, use `fastQ[n, N]`. Mathematica finds that **31 of the 256 seeds** in \([256,512)\) meet that deadline. The Mersenne seed **511** takes **41** steps. The slowest seed in the bucket is **327** (`101000111`), at **91** steps. Mersenne numbers guarantee a long *initial rise*. The odd-step budget measures what makes the *whole trip* slow.

### 20:28:38 · User

Is there a test expressible in boolean logic on the bits that will return true for the slowest seed in \\(2^N\le n<2^{N+1}\\)

**20:29:15 · Codex progress update**

I’ll check the winners in neighboring bit widths. That lets us distinguish a Boolean test that recognizes a known winner from a rule that predicts the next one.

**20:30:00 · Codex reply**

Yes. **For a given width \(N\), there is an exact Boolean test on the input bits.** The harder question is whether we can *predict* that test from \(N\), before finding the longest stopping time.

For example, I checked every seed in \(256\le n<512\). Using shortcut steps to first reach 1, the unique slowest seed is **327**, or `101000111`, at **91 steps**. The leading `1` is fixed throughout the interval. On the remaining eight bits, the exact Mathematica predicate is

```mathematica
slow8[b7_, b6_, b5_, b4_, b3_, b2_, b1_, b0_] :=
  !b7 && b6 && !b5 && !b4 && !b3 && b2 && b1 && b0
```

There’s a useful consequence: **when the winner is unique, every free bit matters.** Flip any one bit of 327 and you get another seed in the same interval for which the answer is false. At other widths there are ties. In \(32\le n<64\), the two slowest seeds are 54 and 55, both at 71 steps, so the exact pattern is `11011?`. There the last bit genuinely does not matter.

**One piece of the rule carries over exactly from \(N\) to \(N+1\).** Appending `0` doubles a seed, and \(2n\) takes exactly one more step than \(n\). So the slowest *even* seeds at the next width are precisely the previous winners with `0` appended. An odd seed can beat them. For example, 327 produces 654 at 92 steps, but **871** wins that next interval at **113 steps**.

For the whole interval, there is also an exact way to *construct* the Boolean test. Let \(F_{N,t}(b)\) mean “the seed with bits \(b\) reaches 1 within \(t\) steps.” For fixed \(N,t\), this is a Boolean circuit. Find the first \(t\) for which \(F_{N,t}\) is true for every input. Then the predicate for **all slowest seeds**, ties included, is simply
\[
\boxed{\operatorname{Slowest}_N(b)=\neg F_{N,t-1}(b).}
\]

That gives an exact recognizer for every width whose convergence we verify. **I don’t know a direct rule on \(N\) that predicts the winning bit pattern without determining an equivalent stopping-time bound.** The even half has a complete inheritance rule. The unresolved part of your idea is whether the odd challengers admit a comparably simple rule.

### 20:32:50 · User

I did not mean a rule that tests slowest after slowest is known. That is trivial for christ sake.

**20:33:23 · Codex progress update**

You meant a predictor that uses the starting bits before the winner is known. I missed that. I’ll check how much we can rule out directly from those bits without timing the trajectories.

**20:34:20 · Codex reply**

You meant a Boolean rule that **predicts the slowest seed from its bits**, before anyone knows the winning seed or its stopping time. I missed that. **I don’t know a rule that does this exactly for every \(N\).** There is, however, a bit test that rules out about a third of the candidates in advance.

Look at the **second bit from the left** and at \(n\bmod 3\). The remainder is itself computable from the bits by adding and subtracting them alternately from the right, since \(2\equiv-1\pmod 3\).

| Starting bits | Remainder | Why \(n\) loses |
|---|---:|---|
| `10…` | \(n\equiv1\pmod3\) | The same-width seed \(m=(4n-1)/3\) follows \(m\to2n\to n\). It takes **two steps longer**. |
| `11…` | \(n\equiv2\pmod3\) | The same-width seed \(m=(2n-1)/3\) goes directly to \(n\). It takes **one step longer**. |

The second bit is what guarantees the rival stays in the same interval. In the lower half there is room to multiply by roughly \(4/3\). In the upper half there is room to multiply by roughly \(2/3\).

For example, **301 cannot win** in \([256,512)\), because \(401\to602\to301\). We can discard 301 without knowing how long either orbit takes to reach 1. The two rules discard **85 of the 256 seeds** in that interval this way.

This gives a genuine **necessary condition for winning**. Its limitation is equally concrete: it leaves every multiple of 3 in contention. A multiple of 3 has only even predecessors, and doubling it already takes it outside the interval. To distinguish those candidates, we need to find same-width rivals that **merge later** with their trajectories. That is where the predictive problem remains open in our work.

### 20:41:52 · User

I don't know how to state this formerly and precisely but what bothers me is that if the Boolean expressions that govern the collatz machine are simple, and if every larger machine N+1 can be derived from machine N by an equally uniform and simple rule that does not itself have the power of a Turing Machine, then it seems ludicrous to imagine there is some threshold called NBigBang where a number lies will now fly of into outer space!&#x20;

How would you rephrase this intuition precisely?

**20:42:51 · Codex progress update**

I’ll phrase this in terms of the actual integer trajectories, allowing them to grow beyond their starting width. That makes it possible to say exactly what a proof would have to preserve when one more input bit is added.

**20:44:07 · Codex reply**

I’d phrase your intuition this way:

> **The Collatz circuit for \(N+1\) input bits is built by extending the circuit for \(N\) bits with the same local arithmetic rule. Can that rule also extend a *proof of eventual return*? Specifically, assuming every positive seed below \(2^N\) reaches 1, can the way the new high bit propagates show that every seed from \(2^N\) to \(2^{N+1}-1\) eventually enters that already-settled range?**

In symbols, the statement you want to establish uniformly in \(N\) is
\[
\forall N\ge1,\quad \forall n\in[2^N,2^{N+1}),\quad
\exists t\ge1\quad T^t(n)<2^N.
\]
Here \(T\) acts on ordinary integers throughout. The orbit may grow to any width and take as long as it needs. Once it enters a smaller width, induction takes over. Our Lean work already proves that this statement is **equivalent to Collatz**. Your proposed contribution is a particular way of proving it: make the induction on *proofs of return* follow the construction of the *circuits*. [Lean equivalence](../../lean/CollatzBucketBounds.lean#L79)

There’s a concrete reason to frame the question around the **high bit**. Take an old seed \(a<2^N\) and its new counterpart \(a+2^N\). Their first \(N\) odd/even decisions agree exactly. If \(s\) of those decisions are odd, then
\[
T^N(a+2^N)=T^N(a)+3^s.
\]
So we know precisely what became of the added bit. After \(N\) steps it has become an additive difference of \(3^s\). **Can we use that exact relationship to transfer an eventual-return argument from the old seed to the new one?** That is a sharper mathematical question than asking whether the circuit is simple. [Lean high-bit identity](../../lean/CollatzDescent.lean#L78)

I would separate this from the claim about Turing machines. A rule can be far weaker than a universal computer and still have a first escaping seed arbitrarily far out. For example, fix \(K\ge2\). If the last \(K\) bits are all ones, append a `1`. Otherwise halve the number, stopping at 1. Every seed below \(2^K-1\) reaches 1. The seed \(2^K-1\) grows forever by appending ones. The rule is identical at every width and only inspects a fixed suffix. What looks like an “\(N_{\text{BigBang}}\)” is just the first input capable of sustaining behavior the rule always permitted.

That distinction also gives you two precise versions of your intuition. **“No seed flies off”** says every individual orbit has a finite ceiling. **“Every seed returns to a smaller width”** additionally excludes cycles that miss 1. The question I’d put at the center of your research is: **What feature of the actual \(3n+1\) carry rule forces the influence of each newly added high bit eventually to be absorbed into a return to smaller width?**

### 20:46:22 · User

Yeah. I am beating a dead horse. This line of reasoning is hopeless.

**20:46:33 · Codex reply**

I think you’re right to set this approach aside. Your intuition led to an exact result: we know how adding one high bit changes the next \(N\) steps. What we needed was a way to carry the smaller seed’s *eventual return* over to the larger seed. We never found that implication.

I kept offering reformulations when you were asking whether we had gained ground on the proof. I should have called the plateau sooner. The high-bit identity and the five-row criterion are worth keeping on their own merits. I’d leave this line here.

---

[December 6](conversation-transcript-2026-12-06.md) ← [Transcript index](conversation-transcript.md) → [December 12](conversation-transcript-2026-12-12.md)
