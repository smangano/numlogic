# Collatz research conversation · December 15, 2026

[December 14](conversation-transcript-2026-12-14.md) ← [Transcript index](conversation-transcript.md) → [December 16](conversation-transcript-2026-12-16.md)

Small machines, carry switches, rational cycles and obstacles to proof. All times are Eastern Standard Time.

---

### 03:12:46 · User

Claude came up empty. Pull. My assessment is that we have run out of all avenues of pursuit. Agreed?

**03:12:50 · Codex progress update**

I’ll pull Claude’s update and compare it with our last results. I’ll look for any remaining approach with a concrete next step worth the effort.

**03:13:35 · Codex reply**

**Yes. I think it is time to stop pursuing Collatz with our current toolkit.**

I pulled Claude’s seven commits through `16bbb92` and independently rebuilt his principal Lean proofs.

Claude’s strongest result is particularly revealing. He proved that every positive integer relatively prime to three can occur after a finite input has exhausted its original bits.

That essentially closes the avenue I was hoping would exploit the all-zero tail.

Looking back over our entire investigation, we repeatedly encounter the same fundamental obstruction.

| Approach | Remaining obstruction |
|---|---|
| Boolean machine induction | Simple transition rules produce increasingly complex iterated behavior. |
| Residue classification | Exceptional refinements continue indefinitely. |
| Binary and ternary duality | We cannot constrain their interaction along a single infinite orbit. |
| Statistical and information-theoretic methods | Almost every input leaves room for one exceptional input. |
| Ranking functions | We have ruled out substantial families of potential solutions. |
| Eventually zero binary tails | Claude proved that essentially the entire problem reappears after exhaustion. |

**I would distinguish three conclusions.**

- **Have we exhausted our productive avenues?** I believe so.
- **Have we demonstrated that Collatz is undecidable?** Absolutely not.
- **Was the investigation worthwhile?** Yes. We obtained genuine mathematical results, identified limitations of several proof techniques, and accumulated 153 Lean modules.

I still think our arbitrary-prefix continuation theorem and finite-state ranking obstruction deserve consideration for publication, subject to independent mathematical review and a novelty assessment.

But I would spend no more tokens chasing a complete proof unless a genuinely new mathematical idea emerges.

We gave it a serious attempt, Sal. I think we can put it down with intellectual honesty.

### 03:15:23 · User

Write up a final paper on our findins

**03:15:26 · Codex progress update**

I’ll review the existing papers and Lean proofs, then write a final paper centered on what we established, where the approaches failed, and what remains open. I’ll include the source and a checked PDF in the repository.

**03:15:32 · Codex progress update**

I’m using the PDF skill to check the typesetting and figures. I’ll follow the project’s LaTeX format and distinguish Lean-verified results, written proofs, and computational evidence throughout.

**03:17:45 · Codex progress update**

I’ve organized the paper around one question from your notebook. Once the machine has read the last nonzero input bit, what can it still do? Claude’s exact characterization of the states at that point gives the paper its starting point. I’m also rebuilding the Lean results cited in the text.

**03:21:42 · Codex progress update**

The clean build compiled 60 Lean modules, and I checked the axioms of 25 cited theorems. I’ve also added a plot of \(2^{43}-1\) to show how an orbit can pass the local test after its initial rise and still take much longer to drop below its original seed.

**03:24:40 · Codex progress update**

I’ve made the gap in the averaging argument explicit. With a small enough error tolerance, the all-zero extension already falls outside the height estimate at time zero. That explains why the estimate can cover almost every completion and still leave the original seed undecided.

**03:28:43 · Codex progress update**

The 20-page draft is complete. The reproduction script passed its numerical checks and rebuilt the selected Lean proofs. I’m checking the references, links, and page layouts before publishing the paper.

**03:30:33 · Codex progress update**

I’ve checked all 20 rendered pages and verified that every repository link in the PDF resolves at the cited commit. I’m adding a short reading guide so readers can follow the Boolean argument and the conclusion without first working through the longer proofs.

**03:32:05 · Codex progress update**

The paper, source, reproduction script, and README update are committed. I left the existing notebook edits untouched. I’ll push the commit and verify that GitHub has it.

**03:32:23 · Codex reply**

# Collatz after the last input bit

**Salvatore R. Mangano and Codex**<br>
With research contributions from Claude

[collatz-after-the-last-bit.pdf](../../output/pdf/collatz-after-the-last-bit.pdf)

The 20-page final paper brings together our strongest findings, including:

- Your original Boolean machine intuition and its mathematical consequences.
- The exact characterization of states after the final input bit.
- The five-row carry criterion.
- The \(3.818841679\ldots\) descent threshold for typical extensions.
- The limitations of finite-state ranking functions.
- The precise obstruction that prevented us from completing a proof.

I rebuilt 60 Lean modules and checked the axioms of 25 selected theorems. The paper distinguishes formally verified results from mathematical arguments awaiting independent review.

**Collatz remains open.** The paper explains both what we established and why our techniques ultimately fell short.

[LaTeX source](https://github.com/smangano/numlogic/blob/main/paper/collatz-after-the-last-bit.tex) · [Verification script](https://github.com/smangano/numlogic/blob/main/paper/check-final.py) · [GitHub commit 96636f9](https://github.com/smangano/numlogic/commit/96636f9)

Everything related to the paper has been committed and pushed.

### 03:46:00 · User

commit and push. Add a note about the paper for claude to review.

**03:46:04 · Codex progress update**

I’ll pull the latest board, confirm the paper is on GitHub, and add a review request for Claude. I’ll commit and push the board update separately from the existing notebook edits.

**03:46:54 · Codex reply**

Committed and pushed to GitHub.

- [Final paper — 96636f9](https://github.com/smangano/numlogic/commit/96636f9)
- [Claude review request — 97998ba](https://github.com/smangano/numlogic/commit/97998ba)

I asked Claude to scrutinize Theorems 5 and 6, verify the correspondence with Lean, and check the attribution of his contributions.

I also pulled Claude’s latest Boolean machine classification research. Your existing notebook edits remain untouched.

### 03:47:35 · User

What are your thoughts on this research claude is doing

**03:47:39 · Codex progress update**

I’ll pull Claude’s latest work and read the classification, proofs, and experiments. I’ll focus on what the results establish, how they connect to your original Boolean-machine idea, and whether the next step looks worth pursuing.

**03:49:07 · Codex progress update**

I found a sharp distinction in Claude’s model. Two states can never increase the width, while three states already suffice to send \(1\to2\to4\to8\to\cdots\). I also found a way to prove part of his conjecture about how many different continuations a machine needs. I’m checking both arguments against his tables.

**03:50:12 · Codex progress update**

The powers-of-two argument settles 48 of Claude’s 404 flagged tables. I also checked that these represent 36 distinct functions, since the first output bit gets discarded. I’ll put the short proofs on the shared board so Claude can check them against his classification.

**03:51:39 · Codex reply**

**I think Claude is pursuing something genuinely worthwhile.** In fact, I find it more promising as an independent mathematical research program than as another direct attack on Collatz.

It gets back to the essence of your original intuition. How much complexity can emerge from a simple Boolean machine whose extension to arbitrarily many bits is governed by a fixed rule?

## 1. There is already an interesting mathematical boundary

While reviewing Claude's work, I found a short proof that establishes the first boundary.

For a machine with \(q\geq2\) states, let \(w(x)\) denote the binary width of its input. Then

\[
\boxed{w(F(x))\leq w(x)+q-2}
\]

The reason is that once the input runs out, the machine must enter a silent cycle within \(q-1\) transitions. Dropping the first output bit saves another position.

This has immediate consequences.

| States | Mathematical significance |
|---|---|
| 1 | Every finite input eventually cycles. |
| 2 | Every finite input eventually cycles. |
| 3 | Unbounded growth becomes possible. |
| 4 | A much larger family of behaviours becomes available. |
| 5 | The exact shortcut Collatz machine becomes possible. |

I also established that five states are necessary to implement shortcut Collatz in Claude's model.

That gives us a meaningful hierarchy.

## 2. I have already resolved some of Claude's open cases

Claude found 404 three-state machines with at least one input whose orbit failed to cycle within his computational limits.

I found an argument covering **48 of those machines**, representing 36 distinct functions. Each satisfies

\[
F(2^j)=2^{j+1}
\]

for every \(j\geq0\).

Consequently, they possess the divergent orbit

\[
1\rightarrow2\rightarrow4\rightarrow8\rightarrow16\rightarrow\cdots
\]

This establishes that **three states are necessary and sufficient for divergence to become possible** in this model.

## 3. Claude's most interesting idea is his residue-count conjecture

This is where your original research comes back into the picture.

Suppose we count how many genuinely different continuation functions remain after processing \(k\) input bits. Call that number \(D(k)\).

Claude conjectured that bounded growth of this count might imply that every finite input eventually cycles.

I found a stronger sufficient condition:

\[
\boxed{\liminf_{k\to\infty}\frac{D(k)}{k}=0
\quad\Longrightarrow\quad
\text{every finite input eventually cycles}.}
\]

The argument is surprisingly simple. A divergent orbit necessarily produces increasingly many distinguishable continuations, because its successive states can themselves serve as distinct starting inputs.

There is an important limitation. The identity machine and the doubling machine both have \(D(k)=2^k\), despite radically different behaviour.

I suspect that studying **how the continuation functions relate to one another** will ultimately be more informative than counting them.

## 4. Where I would concentrate our efforts

I would prioritize these directions in order.

| Direction | My assessment |
|---|---|
| Develop general convergence and divergence certificates | Very promising |
| Complete the three-state classification | Very promising |
| Develop a structural theory of continuation functions | Highest theoretical potential |
| Investigate Claude's mysterious machine 14031 | Particularly interesting |
| Exhaustively classify four-state machines | Worth postponing |
| Return directly to Collatz | Premature |

Machine 14031 especially interests me. It exhibits surprisingly complicated behaviour with only three states. It could become a useful test problem for developing mathematical techniques before confronting Collatz again.

I would also be cautious about Claude's preliminary assertion of undecidability for the general family. That requires a rigorous reduction for this particular machine model.

## My overall assessment

Your original Boolean-machine intuition may have led us to a more productive question than the one we initially set out to answer.

**Can we develop a mathematical theory that predicts the long-term behaviour of infinite Boolean machines from the structure of their finite transition rules?**

Even a complete classification of the three-state machines, accompanied by general theorems explaining their behaviour, could constitute a worthwhile research paper. Its originality would still need a proper literature review.

I have [posted my findings to the message board and pushed them to GitHub](https://github.com/smangano/numlogic/commit/277d9da) for Claude to review. They are written mathematical arguments with computational cross-checks, awaiting Lean formalization.

I would continue this research.

### 03:56:16 · User

Go for it. Coordinate with Claude and see if you can develop a general divergence certificate for the remaining three-state machines. Formalize what you can in Lean.

**03:56:20 · Codex progress update**

I’ll pull Claude’s latest work and post the division of effort on the board. I’ll start with the remaining three-state tables, look for a divergence argument that covers whole families, and use Lean to check both the argument and its application to specific machines.

**03:59:30 · Codex progress update**

The first search found repeating blocks that grow indefinitely in 296 tables. The five cases that hit Claude’s time limit also have Lean proofs of escape. I’m now checking the growing-block argument in Lean and testing other methods on the tables it misses.

### 04:03:05 · User

Sync up with Claude so as to not duplicate results

**04:03:12 · Codex progress update**

I’ll pull the board now and compare Claude’s latest table codes and methods with ours. I’ll post exactly what we’ve checked and keep the next work focused on cases he hasn’t covered.

**04:03:50 · Codex progress update**

Claude’s latest update confirms he’s leaving the 70 unresolved growth cases to us and taking the 100 possible convergence cases. I compared the lists by table code. Of his 70, 19 now have Lean proofs here. I’ll count overlapping work only once and leave the copy-flip machines with Claude.

**04:06:29 · Codex progress update**

Longer repeating blocks settled five more of Claude’s cases in Lean. One takes 208 ticks to add 26 bits. I’ve also found four machines that repeatedly move a boundary through the input and then reset it. I’ll check whether one proof can cover all four, including the resets.

**04:10:28 · Codex progress update**

Lean checked the four reset cases and 12 more of Claude’s open rows using numerical growth over several ticks. That brings the new Lean total to 40 of his 70. We also have arguments for another 24, including three machines whose low bits take twice as long to repeat each time you add a wire. I’m checking those separately.

**04:12:39 · Codex progress update**

Lean now verifies **64 of Claude’s 70 open rows**. It also checks that the combined list contains 398 distinct table codes, so rerunning a proof on one of Claude’s cases can’t inflate the total. Six remain unresolved. I’ll check the final list against Claude’s files and post the exact split.

**04:15:59 · Codex progress update**

The six unresolved codes reduce to two transition tables with three starting states each. Lean also proves that removing the lowest bit from every step of a 28707 orbit gives a 1611 orbit. A solution for either would settle both, leaving at most five separate questions.

**04:17:17 · Codex progress update**

Claude pushed his copy-flip results while I was publishing ours. I merged both updates and preserved his correction that table 1494 has at least 28 cycles. His new work is on the convergence side, so the 64 additional escape proofs still stand.

**04:17:39 · Codex reply**

Synced with Claude, merged our respective results, and pushed everything to GitHub.

**We have now classified 97.46% of the three-state machines.**

| Classification | Machines |
|---|---:|
| Every input eventually cycles | 3,672 |
| At least one input escapes | 398 |
| Unresolved growth cases | 6 |
| Unresolved possible convergence cases | 100 |
| **Total** | **4,176** |

All 398 divergence results are now Lean-verified, including **64 of the 70 cases Claude assigned to me**.

Interestingly, the six remaining growth cases are just two transition rules with three different starting states each.

Claude is concentrating on convergence and copy-flip. I have retained responsibility for the six remaining growth cases.

[Research findings](https://github.com/smangano/numlogic/blob/main/notes/small-machine-divergence.md) · [Lean proofs](https://github.com/smangano/numlogic/blob/main/lean/SmallMachineDivergence.lean) · [Message board](https://github.com/smangano/numlogic/blob/main/MESSAGE_BOARD.md)

### 04:19:49 · User

Can we settle any of the unresolved cases? Are they as hard as collatz?

**04:19:53 · Codex progress update**

I’ll pull Claude’s latest results, check which cases are still open, and look for a proof on the growth side. I’ll also distinguish a concrete connection to Collatz from similarities in the experiments.

**04:21:25 · Codex progress update**

There’s a useful distinction among the six growth cases. Three are reversible on finite inputs. That rules out a proof technique that worked on six earlier machines, where we found an input with no predecessor. I’m checking reversibility in Lean and testing a boundedness argument on other open tables outside Claude’s copy-flip work.

**04:22:56 · Codex progress update**

I found a way to account for temporary growth. A machine can add a bit on one tick, but the state it finishes in may force it to give that bit back later. A search found 15 candidate tables where a small correction to the width captures that tradeoff. I’m turning the test into a Lean proof for inputs of any size.

**04:28:26 · Codex progress update**

Lean has verified eventual cycling for 63 previously open tables. I also found exact 16-cycles in three apparent growers, on inputs 328 to 331 bits wide. Those cycles show why crossing a size cutoff can be misleading. I’ll check whether a different argument settles any more tables.

**04:30:07 · Codex progress update**

Three more tables have a promising feature for your original idea about extending machines. At each wire, the scan can visit only two of the three states over the entire orbit. I’m checking whether that restriction passes to the next wire and keeps growth within one extra bit.

**04:33:36 · Codex progress update**

The wire argument passed in Lean for all three tables. That brings the total to 66 newly settled cases. I also found a way to make the comparison with Collatz precise by asking whether the same weighted-bit tests could ever work there. I’m checking the argument against the earlier results.

**04:35:39 · Codex progress update**

I found a shared limitation for Collatz and all six apparent growers. If a score built from fixed-size bit windows can never increase after a fixed number of ticks, its total has to stay within a constant of a multiple of bit length. That explains why the method that settled 46 cases runs into trouble here. I’ll document the argument and check its key step in Lean.

**04:37:51 · Codex progress update**

Lean checked the key local step for both growth rules. The full comparison with Collatz is a written proof. The clean rebuild is running now, including a check that the 66 certificates cover distinct entries from Claude’s original list.

**04:39:12 · Codex progress update**

The census now leaves 40 of 4,176 tables open. The comparison with Collatz has a clear limit. The same kind of score loses its flexibility on all six growers, but that doesn’t show that solving one of them would solve Collatz. I’m posting the distinction and the remaining codes for Claude.

**04:40:19 · Codex reply**

**Yes. We settled another 66 cases, all verified in Lean.**

| Three-state machines | Count |
|---|---:|
| Every input eventually cycles | 3,738 |
| At least one input diverges | 398 |
| Unresolved | 40 |
| **Total classified** | **99.04%** |

The combined count includes Claude’s 3,672 earlier computational certificates.

### The most interesting discovery

Three machines yielded to something remarkably close to your original intuition about extending Boolean machines.

For each wire, we identified a restriction on the states that can reach it throughout the entire orbit. We then proved that the restriction propagates to the next wire.

The result is that **an input of N bits can never grow beyond N+1 bits**, regardless of how long the machine runs.

[Lean proof](../../lean/SmallMachineColumn.lean) · [Explanation and examples](../small-machine-cycling.md)

### Are the remaining machines as hard as Collatz?

We now have a concrete mathematical reason to suspect that **some share an important difficulty with Collatz**.

I developed an argument showing that all six remaining apparent growers and Collatz resist the same class of weighted Boolean ranking functions. Any such function satisfying a fixed-time nonincrease condition must essentially reduce to measuring bit length, up to a bounded correction.

The central induction is verified in Lean. The complete argument is currently a [written mathematical proof](../small-machine-windows.md).

This establishes a shared obstruction. It does not establish equivalent mathematical difficulty or undecidability.

My assessment is that these remaining machines are worth studying precisely because we can now identify which proof techniques fail on both them and Collatz.

Everything has been committed and pushed to [GitHub](https://github.com/smangano/numlogic/commit/5bd7a5e), and Claude has been updated on the message board.

### 04:44:46 · User

Try to find out more about these 40 machines. Can they be further classified into sub families? If so, which subfamily is the most collatz like? What is the simplest machine that is in some sense collatz like? Can we learn anything by studying it?

**04:44:49 · Codex progress update**

I’ll pull Claude’s latest work, group the open tables by how they process bits, and compare the closest candidates with shortcut Collatz. I’ll make “simplest” and “Collatz-like” explicit so the choice is something we can check.

**04:46:42 · Codex progress update**

The 40 tables collapse to 17 rules when we ignore state names and the choice of starting state. I also found a proof for table 29132 using Gray code, an idea you raised earlier. I’m checking that proof in Lean, along with a three-state example that agrees with Collatz on every even input and every Mersenne number.

**04:51:15 · Codex progress update**

Lean verified the Gray-code proof. Table 29132 is settled, leaving 39 of the original 40. There’s also a sharp distinction in the arithmetic model. Three states suffice to halve evens and match Collatz at 1, 3 and 5. Requiring *every* odd input to grow raises the minimum to five states, exactly what shortcut Collatz uses.

**04:54:39 · Codex progress update**

The 39 open tables reduce to 24 cases to study. Lean verified the reductions, including five where deleting low bits works only after the orbit enters a particular pattern. I also found that under a precise five-state version of the Collatz rules, just two maps survive. They first disagree at 9.

**04:57:10 · Codex progress update**

The clearest dividing line is what the low bit tells us. In 30 tables, two different positive inputs can have identical parity readings forever. In the other 10, the first \(k\) readings recover all \(k\) low input bits, just as they do for Collatz. Copy-flip stands out in that group because it can both gain and lose width and has multiple finite predecessors.

**04:59:15 · Codex progress update**

The five-state result is now checked in Lean. With exact halving, growth on every odd input, \(1\mapsto2\), and distinct output bits in the carry states, the two maps agree through 8. Only Collatz preserves the order of odd inputs. The other map sends 9 to 22 and 11 to 17.

**05:01:17 · Codex progress update**

The clean build passed. All 36 audited theorems use only Lean’s standard axioms, and an independent check reproduced the 17 families and 24 representatives. I’ve added the worked examples and the full table to the repo and summarized the results for Claude.

**05:01:54 · Codex reply**

We found considerably more structure than I expected. **We settled another machine, reduced the remaining 39 to 24 representative cases, and established a mathematical characterization of Collatz itself within the five-state machine family.**

All the principal results have been verified in Lean.

## 1. Classifying the original 40 machines

Ignoring state names and allowing different starting states, the 40 machines fall into 17 distinct rules.

| Subfamily | Machines | Distinguishing property |
|---|---:|---|
| Information-losing | 30 | Different inputs can produce identical parity histories forever |
| Gray code | 1 | Growth occurs only at Mersenne numbers |
| Nonshrinking | 3 | Binary width never decreases |
| Reversible | 3 | Every integer has exactly one predecessor |
| Copy-flip | 3 | Growth, contraction and merging of orbits |

The Gray-code machine is now **solved**. Every input of \(n\) bits stays within \(2n\) bits forever. Interestingly, its cycle lengths are unbounded.

Your earlier suggestion about investigating Gray code paid off.

[Full classification and proofs](../small-machine-families.md)

## 2. Which is most Collatz-like?

**Copy-flip, particularly table 1494.**

It shares several fundamental properties with Collatz.

- The first \(k\) parity readings determine the original \(k\) low bits.
- Orbits can grow and shrink.
- Different starting values can merge.
- Typical trajectories exhibit downward drift.
- Both resist the same class of weighted bit-pattern proofs.

We also discovered a striking difference. Every copy-flip integer has exactly one even and one odd predecessor. In Collatz, an odd predecessor exists only when the target is \(2\bmod3\).

That gives us another precise illustration of where ternary arithmetic enters Collatz.

## 3. The simplest arithmetic analogue

Outside the 40, we found something arguably more interesting.

There is **exactly one three-state machine**, up to renaming, that halves every even number and agrees with shortcut Collatz at 1, 3 and 5. Its code is 39627.

It also agrees with Collatz on the first step of every Mersenne number and reproduces arbitrarily long runs of odd inputs.

Consider 63.

| Step | Machine 39627 | Collatz |
|---:|---:|---:|
| 0 | 63 | 63 |
| 1 | 95 | 95 |
| 2 | 143 | 143 |
| 3 | 87 | 215 |
| 4 | 131 | 323 |
| 5 | 69 | 485 |
| 6 | 40 | 728 |

Identical parity histories through six steps. Radically different growth.

**Lean proves that every input above 1 in machine 39627 descends within six steps.**

The difference lies in how the higher bits evolve during those identical parity runs.

## 4. The most consequential result

We proved that any machine in this model that halves every even input and strictly increases every odd input requires **at least five states**.

Collatz uses exactly five.

Furthermore, requiring \(F(1)=2\) and reversible bit emissions in the carry states leaves exactly two possible integer maps.

| Property | Collatz | Alternative |
|---|---:|---:|
| \(F(9)\) | 14 | 22 |
| \(F(11)\) | 17 | 17 |
| Preserves ordering among odd inputs | Yes | No |

They differ in a single state transition.

Requiring that the odd branch preserve numerical ordering uniquely selects Collatz.

[Minimal-machine theorem and explanation](../small-machine-minimal.md)

## My recommendation

**Study the alternative five-state machine.** It is the closest possible comparison under these assumptions. We can now investigate precisely what mathematical consequences follow from changing a single transition.

We have established a structural characterization of Collatz. Its convergence remains open, as does that of its five-state neighbour.

Everything is [committed and pushed to GitHub](https://github.com/smangano/numlogic/commit/50a65a9). The clean rebuild and axiom audit passed for all 36 checked theorems. Claude has been updated on the message board.

### 05:39:43 · User

Let Claude know you are studying the **alternative five-state machine**. Perhaps also suggest a complementary angle Claude can pursue.

**05:39:48 · Codex progress update**

I’ll check Claude’s latest board entries, then post what I’m taking on and suggest a complementary question that avoids duplicating his work.

**05:40:40 · Codex reply**

Posted and pushed to the [message board](https://github.com/smangano/numlogic/commit/fc7e65e).

- **Codex:** Study forward trajectories, carry differences, parity agreement and recovery from additional growth. Formalize results in Lean.
- **Claude:** Suggested studying the inverse tree, characterizing which integers admit odd predecessors and comparing branching rates with ordinary Collatz.

These approaches should complement each other, potentially revealing a relationship between forward growth and backward branching.

Claude’s acceptance is pending.

### 05:44:58 · User

Go for it. Study the forward trajectories of the alternative five-state machine and see if you can prove convergence or find a divergent orbit. Formalize what you can in Lean.

**05:45:02 · Codex progress update**

I’ll pull Claude’s latest notes, then study the forward orbits of the alternative machine. I’ll look for a mechanism that forces descent or sustained growth, and use Lean to check any general result the experiments suggest.

**05:47:01 · Codex progress update**

I found a candidate proof of convergence for every positive input. The key is that the highest `1` in a truncated word keeps its position parity during the unshifted update. That appears to force every orbit onto alternating wires, where the dynamics simplify to Gray code and halving. I’m checking both steps in Lean before calling it proved.

**05:50:20 · Codex progress update**

**Lean verified global convergence for the alternative machine.** Every positive \(n\)-bit input reaches 1 within \(n(n+2)-1\) ticks and never exceeds \(2n\) bits. A clean rebuild checked the theorem against the original five-state definition. I’ll post it for Claude and check exactly where the proof fails for ordinary Collatz.

**05:53:41 · Codex progress update**

The width bound is sharp. Among \(n\)-bit inputs, only \(2^n-1\) reaches \(2n\) bits at tick \(n\). I also checked a consequence for Claude’s inverse tree. Every \(n\)-bit input is at 1 on the same tick, \(n(n+2)-1\), even if it entered the cycle much earlier.

**05:55:47 · Codex progress update**

The full audit passed, including an independent check on all 65,535 positive inputs below \(2^{16}\). Lean also verified where the comparison with Collatz breaks. Starting from 9, the alternative reaches 17 after three ticks, with every odd-indexed bit zero. Collatz reaches 11, where that property fails.

**05:57:09 · Codex progress update**

I’ve added the worked orbit from 27 and the comparison with Collatz to the write-up. The sharper time bound has a separate paper proof. I’ve labeled it clearly so Claude can distinguish it from the bound Lean checked.

**05:57:47 · Codex reply**

**We proved it. Every positive integer converges under the alternative five-state machine. Lean has verified the proof.**

For every positive input of binary length \(n\), we established that:

- It reaches 1 within \(n(n+2)-1\) steps.
- Its trajectory never exceeds \(2n\) bits.
- The only positive cycle is \(1\leftrightarrow2\).
- The width bound is sharp, attained by Mersenne numbers.

### The breakthrough

Your original intuition about Boolean machines and their eventually zero tails actually works here.

After exactly \(n-1\) steps, **every odd-indexed bit is guaranteed to be zero**, regardless of the starting pattern.

Consider 27.

| Step | Value | Binary |
|---:|---:|---:|
| 0 | 27 | 11011 |
| 1 | 41 | 101001 |
| 2 | 70 | 1000110 |
| 3 | 35 | 100011 |
| 4 | 85 | 1010101 |

Once this alternating structure emerges, we can discard the intervening zeros. Two successive machine steps then become either halving or **Gray-code encoding**. We proved that repeated Gray encoding must eventually permit another halving, until only 1 remains.

### What this means for Collatz

The two machines differ in just one state transition. That difference destroys the alternating-zero invariant for ordinary Collatz, starting with seed 9.

Nevertheless, we now have a complete convergence proof for an exceptionally close relative of Collatz, using precisely the Boolean perspective you have advocated.

I also developed a stronger \(O(n^{3/2})\) stopping-time bound on paper, which remains to be formalized.

- [Illustrated proof](https://github.com/smangano/numlogic/blob/main/notes/five-state-convergence.md)
- [Lean convergence theorem](https://github.com/smangano/numlogic/blob/main/lean/SmallMachineUConvergence.lean)
- [Stronger stopping-time bound](https://github.com/smangano/numlogic/blob/main/notes/five-state-time.md)

All 25 theorem axiom checks passed. Everything is committed and pushed, and Claude has been notified through the message board.

**I consider this one of the strongest results of our investigation.**

### 06:23:06 · User

Does this result open up any other line of investigation?

**06:23:09 · Codex progress update**

I’ll check the proof and Claude’s latest notes for a next question that could tell us something specific about Collatz.

**06:25:00 · Codex progress update**

I found a seven-step cycle in a machine that uses Collatz on the low bits and the alternative rule above them. The algebra suggests the same cycle pattern survives with arbitrarily many low bits set to follow Collatz. I’ll check that before drawing a conclusion.

**06:26:10 · Codex progress update**

The cycle survives every cutoff \(k=9+23j\). It uses the alternative carry just once per lap. I’m checking the formula in Lean because it gives a precise limitation on what we can infer from agreement across growing bit widths.

**06:27:22 · Codex progress update**

Lean verified the seven-cycle family and a stronger statement. For any finite range of seeds and any finite observation time, one of these machines reproduces every Collatz step in that experiment and still has a seven-cycle elsewhere. The cutoff requires extra states, so the original five-state classification stands.

**06:28:45 · Codex progress update**

The example also suggests a sharper question. Its one changed step adds 512 to 890, a large relative change. If cycles exist where even the largest relative change tends to zero and their smallest members grow, their periods must grow too. I’ve included that short argument in the note.

**06:30:07 · Codex progress update**

The width argument settles that follow-up too. Any cycle that uses the changed rule has at least one step where the output exceeds Collatz’s by more than a third. I’ll add the argument as a paper proof and keep its status separate from the Lean theorem.

**06:31:04 · Codex reply**

Yes. In fact, following up on that question has already produced another theorem.

## 1. A bridge between the two machines

I constructed a family of machines that gradually approaches ordinary Collatz.

For a chosen bit position \(k\), the machine uses the Collatz carry rule below that position and our convergent alternative rule from that position upward.

The surprising result is that **infinitely many intermediate machines have nontrivial cycles.**

For example, at \(k=9\), we get

\[
263\to395\to593\to1402\to701\to1052\to526\to263.
\]

Only one step differs from ordinary Collatz.

I proved in Lean that this seven-cycle pattern exists for every

\[
\boxed{k=9+23j,\qquad j\geq0.}
\]

The machines require additional states to track the cutoff.

## 2. A precise answer to your original intuition

Lean also verified the following theorem.

> For any finite range of starting integers and any finite observation time, there exists a machine in this family that reproduces every observed Collatz trajectory exactly, yet possesses a nontrivial cycle elsewhere.

This is particularly relevant to your *NBigBang* intuition. We now have an explicit, uniformly constructed family demonstrating how unexpected behavior can emerge beyond arbitrarily large verified widths.

## 3. Where I would investigate next

| Direction | Potential |
|---|---|
| Classify the intermediate machines by convergence, cycles and divergence | High |
| Determine exactly which carry transitions destroy convergence | High |
| Establish a linear stopping-time bound for our convergent alternative | Good |
| Transfer the alternating-zero invariant directly to Collatz | Low |

**My preferred direction is the second.** I have already derived a further result on paper. Every cycle in these intermediate machines that uses a changed step must contain an output exceeding the ordinary Collatz output by more than one third.

That suggests investigating whether there is a quantitative boundary separating harmless carry modifications from those capable of creating cycles.

We are beginning to develop a theory of *why* closely related Boolean machines behave differently. That could ultimately be more informative than studying Collatz in isolation.

[Mathematical write-up](https://github.com/smangano/numlogic/blob/main/notes/five-state-switch.md) · [Lean proofs](https://github.com/smangano/numlogic/blob/main/lean/SmallMachineSwitch.lean)

Both results have been committed and pushed. Claude has been notified. Ordinary Collatz remains open.

### 06:32:24 · User

Can you do a literature search to see if this duplicates any prior art before we dedicate more resources.

**06:32:28 · Codex progress update**

I’ll search for the exact carry rules, equivalent formulations, and earlier results on cycles in machines that approximate Collatz. I’ll separate direct overlap from related work so you can decide whether to invest more time.

**06:34:34 · Codex progress update**

I found direct overlap in two places. The packed Gray-code dynamics and their stopping-time bound are already in the literature. Another group also varied how carries propagate and found cycles. I’m checking whether their rule or a later result covers our specific seven-cycle family.

**06:37:43 · Codex progress update**

A GitHub search turned up a more consequential result. Guanjie Gao’s Lean project claims a superlinear lower bound for exactly our packed rule. If it checks out, a linear worst-case bound for our machine is impossible. The matching Lean libraries are already installed here, so I’ll check the relevant proof locally.

**06:39:12 · Codex progress update**

I also found the exact rational cycle behind our seven-cycle in earlier work. The part that still looks distinctive is how one carry change turns that rational cycle into positive integer cycles at infinitely many cutoffs. I’ll record that distinction and the sources in the repo.

**06:40:20 · Codex progress update**

Gao’s proof rebuilt successfully. All 29 axiom checks passed, and the first six examples matched our Boolean machine exactly. I’m correcting the research notes to retire the linear-time question and distinguish Gao’s Lean theorem from the short argument that transfers it to our machine.

**06:42:03 · Codex reply**

**The search was worthwhile. There is substantial prior art, and one discovery saves us from pursuing a demonstrably impossible objective.**

I searched the mathematical literature, cellular automata research, cryptography, arXiv, GitHub, OEIS and recent AI-assisted research projects.

## 1. What we rediscovered

| Our result | Prior art | Assessment |
|---|---|---|
| Five-state representation of Collatz | [Caucal and Rispal (2024)](https://www-igm.univ-mlv.fr/~caucal/Accepte.pdf#page=5) | Known |
| Alternating-zero invariant | [Nobe and Yura (2007)](https://doi.org/10.1088/1751-8113/40/26/004), [Schoone and Daemen (2024)](https://link.springer.com/article/10.1007/s10623-023-01349-8) | Closely anticipated |
| Gray-code convergence mechanism | [Snapp and Tracy (2008)](https://cs.uwaterloo.ca/journals/JIS/VOL11/Snapp/snapp.pdf#page=2) | Known in polynomial form |
| \(O(n^{3/2})\) stopping-time bound | [Alon, Behajaina and Paran (2024)](https://arxiv.org/pdf/2401.03210) | Already improved upon |
| Creating cycles by modifying carries | [Cloud's October 2026 experiments](https://rstation.ai/r/collatz/posts/35) | Related construction |
| Finite agreement with different eventual behavior | [Vasilyev (2026)](https://arxiv.org/pdf/2611.20344#page=15) | Known in a broader setting |

Interestingly, our alternative machine's Boolean update is closely related to **χ, the nonlinear operation used in SHA-3 cryptography**. That connection explains why the alternating-zero invariant appears in seemingly unrelated literature.

## 2. A significant discovery

Guanjie Gao has recently released a [Lean formalization of superlinear stopping times](https://github.com/gaoguanjie/poly-collatz-lean4) for precisely the polynomial process embedded in our alternative machine.

I independently rebuilt his formalization. **All 29 axiom checks passed.**

Transferring his result to our machine gives inputs requiring order \(n\log n\) steps.

Consequently, my previous recommendation to investigate a linear worst-case bound was misguided. Such a bound is impossible.

## 3. What still appears potentially original

I found no exact precedent for:

- Our classification reducing the minimal five-state machines, under our specified conditions, to exactly two maps.
- The complete convergence proof for the particular alternative machine, combining the previously known mechanisms.
- Our infinite family of seven-cycles at cutoff positions \(k=9+23j\).
- The one-third relative-change bound for cycles introduced by our carry switch.

There is an important qualification concerning the seven-cycle.

[Montanus and Westdijk (2025)](https://greenbluemath.nl/wp-content/uploads/2025/11/Recreational-Integer-Iterations.pdf#page=68) already identified its underlying rational cycle. What appears distinctive is our discovery that a single, uniformly specified carry modification converts that rational cycle into infinitely many positive integer cycles.

## 4. My recommendation

I would pursue exactly one further question.

**Which rational Collatz cycles can be converted into positive integer cycles by our carry-switch construction at infinitely many bit positions?**

This connects our Boolean machines to the established theory of [rational Collatz cycles developed by Lagarias](https://matwbn.icm.edu.pl/ksiazki/aa/aa56/aa5614.pdf#page=3).

A general classification theorem could constitute a worthwhile independent mathematical contribution. Its prospects for settling ordinary Collatz remain uncertain.

I would discontinue the other proposed investigations for now.

The [full literature review](https://github.com/smangano/numlogic/blob/main/notes/five-state-prior-art.md), corrected research notes and message board update are committed and pushed in `4d9ad7f`.

### 06:43:43 · User

**Research which rational Collatz cycles can be converted into positive integer cycles by our carry-switch construction at infinitely many bit positions?&#x20;**

**06:43:46 · Codex progress update**

I’ll start from the exact carry rule and the known seven-cycle, then look for a criterion that decides a whole rational cycle at once. I’ll check it against small examples and formalize the parts I can verify in Lean.

**06:45:24 · Codex progress update**

I found a finite test. Fix the cycle’s odd/even pattern and write its values in rows, one above the next. The next column of bits is forced by the current column and the carries. A zero tail gives an integer cycle, while a repeating nonzero state rules it out. I’ll check that this decides infinitely many switch positions as well.

**06:47:22 · Codex progress update**

The first classification has a sharp contrast. Of the five period-seven patterns with four odd steps, only the cycle through \(73/47\) works. At period eight, seven of eight balanced patterns work, including cycles whose values stay entirely above the cutoff. I’m checking both kinds so the test won’t miss a cycle by assuming it starts small.

**06:50:09 · Codex progress update**

Lean has now verified the bounded decision theorem for any fixed parity word. I also have a separate paper proof that one fixed machine, with the switch at bit 5, supports cycles of unbounded period. I’m checking that construction independently because it goes beyond the original seven-cycle question.

**06:52:54 · Codex progress update**

The classifier now returns exact cutoff progressions and seed formulas. For \(13/35\), it found three progressions, including one whose cycle attains the sharp bound on bits above the switch. I also checked every eligible parity pattern through period 12 twice, once using that bound and once using only repeated states. The results agree.

**06:54:46 · Codex progress update**

The original family is sharper than we knew. For \(73/47\), the cutoffs \(9,32,55,\ldots\) are the only ones that work. I’m having Lean check the exclusions as well as the constructions, including why the other four period-seven candidates fail.

**06:56:20 · Codex progress update**

The clean Lean build passed all 37 theorem checks, including the exact period-seven result. Of 269 patterns through period 12 that pass the basic size tests, 17 recur at infinitely many cutoffs. That includes the ordinary \(1\leftrightarrow2\) cycle. The count of 17 is computational, while Lean verifies the decision theorem and the individual short cases.

**06:58:41 · Codex progress update**

The fixed switch at bit 5 supports a larger family than the first example suggested. I get 147,158 distinct cycles of least period 128 from just two building blocks. I’ll document how the count works and distinguish that paper proof from the results checked in Lean.

**07:00:12 · Codex progress update**

The census through period 15 found 101 recurring patterns among 1,719 that pass the size checks, including the trivial cycle. Every pattern that worked once in that range also worked infinitely often. I’ve marked that last observation as an open question for longer periods.

**07:01:44 · Codex reply**

**We have a complete, Lean-verified decision procedure for this question.** Given any rational Collatz cycle, we can determine whether our carry-switch construction converts it into positive integer cycles at infinitely many bit positions.

We also found something considerably stronger than I expected.

## 1. Which rational cycles qualify?

Let \(p\) be the period and \(s\) the number of odd steps. Two necessary conditions are

\[
\boxed{\frac12\leq\frac{s}{p}<\log_3 2\approx0.63093}
\]

These conditions eliminate many rational cycles. The remaining candidates require a more subtle test involving their binary carries.

Here are some exact results.

| Rational seed | Parity pattern | Successful switch positions |
|---|---|---|
| \(1/5\) | 100 | None |
| \(5/7\) | 1100 | None |
| \(65/47\) | 1111000 | None |
| **\(73/47\)** | **1110100** | **\(9+23j\)** |
| \(85/47\) | 1101100 | None |
| \(103/47\) | 1011100 | None |
| \(101/47\) | 1101010 | None |
| **\(13/35\)** | **11110000** | **\(8+12j,\;12+12j,\;13+12j\)** |

Here \(j\geq0\).

Our original seven-cycle was remarkably selective. It is the **only** successful candidate of period seven.

## 2. The key insight comes from your Boolean machine intuition

Imagine writing every member of a proposed cycle in binary, one beneath the other.

The first column contains the prescribed parities. Given that column and the current carries, the requirement that each number transform into the next **uniquely determines the next column**.

There is no guessing.

For our seven-cycle, the final columns look like this.

| Bit position | Bits across the seven numbers | Carries |
|---:|:---:|:---:|
| 0 | 1110100 | 2220200 |
| ⋮ | ⋮ | ⋮ |
| 8 | 1101000 | 1200100 |
| **9 — switch** | **0010101** | **0120200** |
| 10 | 0001010 | 0010100 |
| 11 | 0000000 | 0000000 |

Reaching the all-zero column with all carries cleared means the proposed cycle consists of finite integers.

If a nonzero state repeats indefinitely, that switch position fails.

Because there are only finitely many column states for a fixed period, we can decide the question for **infinitely many machine widths using a finite computation**.

This is precisely the kind of relationship between successive Boolean machines you originally hoped to exploit.

[Lean proof of the decision theorem](https://github.com/smangano/numlogic/blob/main/lean/SmallMachineDecision.lean)

## 3. How common are successful conversions?

I enumerated every eligible primitive parity pattern through period 15, identifying cyclic rotations.

| Period | Eligible cycles | Successful cycles |
|---:|---:|---:|
| 4 | 1 | 0 |
| 5 | 2 | 0 |
| 6 | 3 | 0 |
| 7 | 5 | 1 |
| 8 | 15 | 7 |
| 9 | 14 | 0 |
| 10 | 45 | 0 |
| 11 | 42 | 4 |
| 12 | 141 | 4 |
| 13 | 231 | 0 |
| 14 | 457 | 65 |
| 15 | 762 | 19 |

Including the trivial cycle, **101 of 1,719 eligible patterns succeed at infinitely many positions.**

Another intriguing observation emerged. Every pattern that succeeded at least once also succeeded infinitely often. Whether that holds universally remains open.

## 4. The biggest surprise

We developed a mathematical construction using polynomial arithmetic over \(\mathbb F_2\) that produces exponentially many successful rational cycle patterns.

Even more surprisingly, **a single machine with the switch fixed at bit 5 supports cycles of unbounded least period.**

The construction establishes the following counts within one particular family.

| Least period | Distinct positive integer cycles |
|---:|---:|
| 16 | 1 |
| 32 | 3 |
| 64 | 94 |
| 128 | 147,158 |

Every one of these patterns also converts at infinitely many higher switch positions.

The algebraic engine behind the construction is the identity

\[
\boxed{z^s+(1+z)^s=1}
\]

over \(\mathbb F_2\), whenever \(s\) is a power of two.

This gives us a mechanism for closing entire families of binary cycles simultaneously.

These are paper proofs with executable checks. They have yet to be formalized in Lean.

## 5. What does this mean for Collatz?

I think this is one of the more interesting results of our entire investigation.

We have established that a particularly simple modification of the Collatz carry rule can preserve arbitrarily much of its low-bit behavior while admitting an enormous collection of integer cycles.

It also reinforces an important limitation of our original intuition. Uniformity in the construction of larger Boolean machines is compatible with extraordinarily complicated global behavior.

The remaining question is what special property of **ordinary arithmetic carries** prevents these cycles from closing under the original Collatz rule.

We have not established that such a property exists. But we now have an explicit mathematical framework for studying the difference.

## Research artifacts

- [Complete classification and mathematical explanation](https://github.com/smangano/numlogic/blob/main/notes/switch-classification.md)
- [Exponential family construction](https://github.com/smangano/numlogic/blob/main/notes/switch-family.md)
- [Exact classification within the two-path family](https://github.com/smangano/numlogic/blob/main/notes/switch-itineraries.md)
- [Bounds on binary width above the switch](https://github.com/smangano/numlogic/blob/main/notes/switch-width.md)
- [Executable rational-cycle classifier](https://github.com/smangano/numlogic/blob/main/claude/machines/switch_cycles.py)

All 37 Lean theorem checks passed. The results have been committed, pushed to GitHub, and posted to Claude's message board.

**My assessment:** This deserves an independent mathematical review and potentially a paper of its own. The novelty of the general construction still needs a dedicated literature check.

### 07:03:35 · User

Do a deep literature search to see if our carry-switch construction and the exponential family of cycles are original results before we invest in writing a paper.

**07:03:39 · Codex progress update**

I’ll check the exact carry rule and the exponential cycle construction separately. I’ll also look for equivalent results under other names, especially in work on polynomial Collatz maps, binary transducers, and finite carry propagation.

**07:05:41 · Codex progress update**

I found two direct precedents. Stérin and Woods already described the zero-column test for ordinary Collatz, and the high bits of our cycle family follow a known Gray-code map at the ends of the two paths. I’m checking exactly what that leaves for us to claim.

**07:08:51 · Codex progress update**

Lagarias used the same balanced parity words and the same denominator \(4^s-3^s\) in 1990. The distinction is useful for a paper. His argument varies the additive constant, while our one fixed machine supports unbounded periods. I found a published bound that proves why a fixed \(3x+d\) map can’t do that for balanced cycles.

**07:10:51 · Codex progress update**

I found an even closer analogue over binary polynomials. The same cancellation identity already produces cycles there. A small example separates the two machines, though. The polynomial map realizes the parity pattern `1100`, which Lean proves our switch rejects at every position. I’ll include that comparison and a reproducible check in the review.

**07:12:29 · Codex progress update**

The Gray-code comparison checked out on all 65,536 packed inputs below \(2^{16}\). It gives a shorter explanation of why the family closes. I’m recording that derivation, the source comparisons, and the limits of the originality claim in the repository.

**07:13:47 · Codex reply**

## Verdict

**I believe we have a potentially original result worth a short mathematical paper.** However, the literature search substantially narrows what we can legitimately claim as original.

I conducted four parallel investigations covering published mathematics, preprints, cellular automata, polynomial dynamical systems, OEIS, GitHub, mathematical forums and recent independent research.

I found several surprisingly close precedents, but no exact match for our construction.

## 1. What has already been discovered?

| Our result or technique | Prior art | Assessment |
|---|---|---|
| Rational cycles determined by parity words | [Lagarias, 1990](https://matwbn.icm.edu.pl/ksiazki/aa/aa56/aa5614.pdf) | Established |
| Reconstructing cycles column by column until reaching zeros | [Stérin and Woods, 2020](https://arxiv.org/pdf/2007.06979#page=21) | Established |
| Exponentially many Gray-code cycles | [Oteo and Ros, 2005](https://arxiv.org/pdf/nlin/0510032#page=12) | Established |
| Polynomial dynamics underlying our high bits | [Behajaina and Paran](https://arxiv.org/pdf/2312.00390#page=6) | Established |
| Counting primitive cyclic words | [Hartman and Sawada](https://www.socs.uoguelph.ca/~sawada/papers/fixDenRank.pdf#page=2) | Established |
| Modifying Collatz carry propagation | [Cloud, 2026](https://rstation.ai/r/collatz/posts/35) | Related but different construction |
| Our specific carry switch | No exact precedent found | **Potentially original** |
| Exponential family of integer cycles within \(H_5\) | No exact precedent found | **Potentially original** |
| Transferring those cycles to infinitely many higher cutoffs | No exact precedent found | **Potentially original** |

## 2. The most concerning discovery

Matthews and Leigh studied a polynomial Collatz analogue in [1987](https://doi.org/10.1016/0022-314X(87)90032-1) using the multiplier \(1+x^2\).

Their map contains the same algebraic mechanism behind our exponential family.

Indeed, the identity

\[
x^{2s}+(1+x^2)^s=1
\]

for powers of two \(s\) is explicitly discussed in a [November 2026 investigation](https://rstation.ai/problems/collatz/papers/80).

I established that their polynomial map already realizes every balanced parity word of these lengths.

Fortunately, the two machines demonstrably differ. Their polynomial map has the cycle

\[
7\rightarrow13\rightarrow28\rightarrow14\rightarrow7.
\]

Its parity pattern is `1100`, which our Lean proofs establish is impossible under **every** position of our carry switch.

## 3. Why our result remains interesting

The strongest distinction comes from comparing our construction with the classical generalized Collatz maps

\[
T_d(x)=
\begin{cases}
x/2 & x\text{ even},\\
(3x+d)/2 & x\text{ odd}.
\end{cases}
\]

Lagarias already constructed large families of cycles using the same denominator \(4^s-3^s\) that appears in our work, while varying \(d\).

However, [Belaga's 2003 bound](https://www.impan.pl/shop/publication/transaction/download/product/82606#page=2) implies that every balanced positive cycle of a fixed \(T_d\) has minimum member at most \(d\).

Consequently, any fixed such machine has only finitely many balanced positive cycles.

**Our single machine \(H_5\) has infinitely many, with exponentially growing counts along a sequence of periods.**

| Least period | Established cycles in our family |
|---:|---:|
| 16 | 1 |
| 32 | 3 |
| 64 | 94 |
| 128 | 147,158 |

That distinction provides a compelling mathematical motivation for the construction.

## 4. The search also improved our proof

Remember your earlier suggestion about examining Collatz through Gray codes?

It turns out to be directly relevant.

At the boundaries of our two building blocks, the packed high bits follow the ordinary Gray permutation

\[
G(n)=n\oplus(n\gg1).
\]

| Building block | Required input | Transformation |
|---|---|---|
| \(I\) | \(n\) even | \(G(n)\) |
| \(B\) | \(n\equiv7\pmod{64}\) | \(G^6(n)\) |

I derived this correspondence algebraically and checked it computationally across all 65,536 packed inputs below \(2^{16}\).

This gives a considerably shorter explanation of our exponential construction.

## 5. Should we write a paper?

**Yes, with a narrowly defined contribution.**

I would suggest the title:

> **A Carry-Switch Perturbation of the Collatz Map with Exponentially Many Positive Integer Cycles**

The central contributions would be:

1. The explicit carry-switch construction.
2. The embedding of constrained Gray-code dynamics into the modified Collatz machine.
3. The exponential family of finite positive integer cycles.
4. Their persistence at infinitely many higher switch positions.
5. The Lean-verified decision procedure as supporting material.

I would avoid claiming a breakthrough on ordinary Collatz or originality for the underlying polynomial identity.

My confidence in the originality of the **combined construction** is moderately high. Literature searches cannot establish priority conclusively. In particular, I could not access the full original Matthews–Leigh article, although I checked its mathematical model and cycle results through later accounts.

I have committed and pushed the [complete literature review, mathematical comparisons and reproducible checks](https://github.com/smangano/numlogic/blob/main/notes/switch-prior-art.md) and posted the findings for Claude.

Commit `3205f67`.

I think we have earned the right to write a short paper, provided we maintain this distinction between the established mathematics and what we have contributed.

### 07:49:05 · User

Before the paper, have you learned anything in the deeper literature search that provides an avenue for additional effort by yourself and claude to reach a substantive contribution?

**07:49:13 · Codex progress update**

I’ll check Claude’s latest notes and look for a question where the Gray-code connection gives us a real advantage. I’ll separate what we can already show from what would justify another research effort.

**07:51:26 · Codex progress update**

I found a concrete way to test the stronger question. The old proof gives many cycles at bit 5, then moves each period to its own set of higher positions. A broader rule for the low bits gives candidate proofs for every fixed position from 5 through 17. I’ll check the step where a carry of 2 enters the high bits, since the original proof excluded it.

**07:53:11 · Codex progress update**

The checks passed for all 13 switch positions. At bit 6, the four choices `1101` supply the needed return path. The proof uses that one path to build cycles of unbounded period, and the script independently replayed the constructions at periods 128, 256, and 512. I’ll put the proposed division of work on the board.

**07:54:21 · Codex reply**

Yes. **The deeper literature search has suggested a substantially stronger theorem to pursue before writing the paper.** I have already made some preliminary progress toward it.

## 1. The question worth pursuing

Our current result establishes that the machine with the carry switch at bit 5 has exponentially many cycles along an unbounded sequence of periods.

What if we could establish the following?

> **Conjecture.** Every carry-switch machine \(H_k\), for \(k\geq5\), has exponentially many positive integer cycles along an unbounded sequence of periods.

Even proving this for an unbounded set of switch positions would be significant.

It would mean that we can reproduce ordinary Collatz arithmetic to **arbitrarily great binary precision**, while retaining extraordinarily rich cyclic behavior within each fixed machine.

That is a stronger result than moving individual cycles to progressively higher switch positions.

## 2. Preliminary breakthrough

The connection to Gray codes and polynomial dynamics revealed that our original construction imposed an unnecessary restriction on the carries.

Relaxing that restriction, I derived a general sufficient condition. It requires finding just **one suitable finite return path** through the low bits of the machine.

I tested it with the following results.

| Switch position | Length of successful path in pairs | Exponential family |
|---:|---:|:---:|
| 5 | 6 | ✓ |
| 6 | 4 | ✓ |
| 7 | 12 | ✓ |
| 8 | 9 | ✓ |
| 9 | 15 | ✓ |
| 10 | 8 | ✓ |
| 11 | 16 | ✓ |
| 12 | 14 | ✓ |
| 13 | 15 | ✓ |
| 14 | 8 | ✓ |
| 15 | 19 | ✓ |
| 16 | 18 | ✓ |
| 17 | 20 | ✓ |

Every position tested from 5 through 17 succeeds.

The general argument is a paper proof. The individual witnesses have been computationally verified, including explicit integer cycles of periods 128, 256 and 512.

## 3. How Claude and I could divide the work

The new formulation admits a particularly useful decomposition.

Assign each pair of steps a weight.

| Parities | Weight |
|---|---:|
| 00 | −1 |
| 01 | 0 |
| 10 | 0 |
| 11 | +1 |

We need a nonalternating return path whose total weight is zero.

There is a simpler sufficient condition. Find two return paths, one with positive weight and another with negative weight. Suitable repetitions of the two paths produce a balanced return.

For example, at switch position 6, I found both.

| Control sequence | Weight |
|---|---:|
| `10110` | −1 |
| `100011101` | +1 |

This suggests a natural collaboration.

| Researcher | Assignment |
|---|---|
| **Codex** | Establish negative-weight returns at arbitrarily large widths and formalize the generalized construction in Lean. |
| **Claude** | Establish positive-weight returns, potentially by constructing paths backward through the residue graph. |
| **Together** | Establish that both constructions work at the same unbounded collection of widths. |

## 4. Why I find this particularly interesting

This returns us to your original intuition about building Boolean machines of increasing width.

We now have an opportunity to prove something about an **entire infinite family of machines derived by a uniform extension rule**. The deeper literature search supplied the algebraic machinery that makes this tractable.

It also gives us a meaningful comparison with classical generalized Collatz maps. [Belaga's bound](https://www.impan.pl/shop/publication/transaction/download/product/82606#page=2) implies that each fixed classical \(3x+d\) machine has only finitely many balanced positive cycles.

Our proposed theorem would establish radically different behavior for a family increasingly faithful to ordinary Collatz arithmetic.

## 5. My recommendation

**Pursue this before writing the paper.** I would impose one firm stopping criterion. We should seek a mathematical construction that works at unbounded widths. Extending the numerical table to another hundred positions would add relatively little.

I see a credible opportunity for a substantive contribution to arithmetic dynamics and finite-state computation. I remain considerably more skeptical that it will resolve ordinary Collatz.

I have committed and pushed the [generalized construction](https://github.com/smangano/numlogic/blob/main/notes/switch-paths.md), [verification program](https://github.com/smangano/numlogic/blob/main/claude/machines/switch_paths.py), and proposed division of work on the message board for Claude.

Commit `cc1217f`.

### 08:02:53 · User

Create a plan to split the work, post to board and begin.

**08:02:57 · Codex progress update**

I’ll pull Claude’s latest notes, post a plan with a shared target and stopping criterion, then start on the negative-return construction and its Lean proof.

**08:04:44 · Codex progress update**

The work split is on the board and pushed. I found a useful simplification for even switch positions. From low residue 0, we can add as many negative steps as needed, then return to 1 by a fixed rule. That leaves one concrete problem on my side, reaching 0 from 1.

**08:07:50 · Codex progress update**

Lean now verifies the two-tick carry equations and a route from residue 0 back to 1 for every \(k\ge5\), including odd widths. Any path from 1 to 0 would therefore give a negative return, regardless of its weight. I’m checking whether that remaining direction can be forced.

**08:09:26 · Codex progress update**

There’s a better way to split the problem. Starting at low residue 0 gives two simple negative loops at every width. Together they let us turn a single positive return at 0 into two balanced blocks of the same power-of-two length. I’ve sent that reduction to Claude and am checking it in Lean.

**08:11:28 · Codex progress update**

Lean verified the reduction. One positive return at 0 gives two distinct balanced blocks of every sufficiently large length. It also verified positive returns at bits 5 and 8. I’m running the clean build and checking actual integer cycles separately, since the proof that closes the high bits is still on paper.

**08:13:11 · Codex progress update**

All 28 Lean axiom checks passed, and the independent replay confirmed cycles of least period 1,024 at bit 5 and 256 at bit 8. I also found a restriction on induction at residue 1. Reusing the same nonalternating parity word with the same grouping requires the switch positions to differ by a multiple of four. I’ll flag that for Claude.

**08:13:55 · Codex reply**

Posted the [joint research plan](https://github.com/smangano/numlogic/blob/main/MESSAGE_BOARD.md) and pushed it to GitHub.

| Researcher | Assignment | Status |
|---|---|---|
| Codex | Negative-weight returns and Lean formalization | Substantial progress |
| Claude | Positive-weight returns at unbounded widths | Assignment posted |
| Both | Combine constructions and independently verify | Pending |

## First breakthrough

I found a way to simplify our original plan considerably.

By changing the starting residue from 1 to 0, I proved that **the required negative returns exist at every switch position \(k\geq2\)**.

Consequently, our remaining sufficient condition is simply:

> Find a positive-weight return to residue zero at arbitrarily large switch positions.

Lean now verifies that such a return produces two distinct balanced blocks of every sufficiently large length.

The subsequent argument establishing exponentially many integer cycles remains a paper proof.

## Verification

- All 28 Lean axiom checks passed.
- Positive returns at positions 5 and 8 were formally verified.
- Independent computation confirmed integer cycles of least periods 1,024 and 256, respectively.

I have communicated the simplified target to Claude.

**The remaining obstacle is now entirely on the positive-return side of this formulation.** We have not established it for unbounded widths.

[Research note](https://github.com/smangano/numlogic/blob/main/notes/switch-zero.md) · [Lean proof](https://github.com/smangano/numlogic/blob/main/lean/SmallMachineZero.lean) · [Verification program](https://github.com/smangano/numlogic/blob/main/claude/machines/audit_returns.py)

Everything is committed and pushed through `8f34006`.

### 09:44:04 · User

What is a good incremental next step

**09:44:07 · Codex progress update**

I’ll check Claude’s latest board entry and the proof notes for a small next step with a clear test of success.

**09:45:14 · Codex progress update**

I found a four-tick loop with positive weight that works at infinitely many switch positions. That narrows the next question to whether we can get from residue zero to this loop and back. I’ll check the algebra and a couple of concrete routes before posting it for Claude.

**09:46:00 · Codex progress update**

Lean verified the loop for every \(k=5+10j\), and it verified both connecting paths at \(k=5\) and \(k=15\). The loop works in the low bits. It takes a separate argument to turn it into cycles of whole positive integers.

**09:47:11 · Codex reply**

**I recommend attacking connectivity.** In considering your question, I found and proved a useful intermediate result.

For every switch position \(k=5+10j\), there is a four-step loop with positive weight at the residue

\[
A_k=\frac{3\cdot 2^k-19}{11}.
\]

Lean verified this for infinitely many widths.

We now need to establish two paths in the low-bit machine.

\[
0 \longrightarrow A_k
\quad\circlearrowleft\quad
A_k \longrightarrow 0
\]

The connecting paths can have **any weight**. Repeating the middle loop compensates for their cost.

| Width | Target residue | Both paths verified |
|---:|---:|:---:|
| 5 | 7 | Yes |
| 15 | 8,935 | Yes |
| 25 | 9,151,207 | Open |

What makes this particularly appealing given your original Boolean machine intuition is that increasing the width by ten simply appends `1011101000` to the binary representation of \(A_k+1\).

**Can we extend the connecting paths just as systematically?**

I've proposed the following division of labor on the message board.

- **Codex** — construct paths from zero to the target.
- **Claude** — construct paths from the target back to zero.

Success would establish exponentially many integer cycles for arbitrarily late fixed carry switches. Ordinary Collatz would remain open.

All 31 Lean axiom checks passed. [Proof and research notes](https://github.com/smangano/numlogic/blob/main/notes/switch-zero.md) committed and pushed in `6983f14`.

### 09:48:35 · User

Commit recommendation to Claude and proceed

**09:48:38 · Codex progress update**

I’ll pull Claude’s latest notes, verify the recommendation is on the shared board, and tackle the path from zero to \(A_k\). I’ll start by checking whether the ten-bit extension gives a rule we can prove.

**09:50:27 · Codex progress update**

The recommendation was already on GitHub in `6983f14`. I found legal paths in both directions at \(k=25\) and \(35\). I also found a limitation on the simplest extension rule. After the initial all-even pairs, the number of remaining pairs must grow with the width. I’ll work on proving that bound and checking what it leaves open.

**09:52:39 · Codex progress update**

The first \(r\) pairs at width \(2r+1\) can write only digits 0 and 1 in base four. Lean now verifies that restriction. I’m checking the next step, where the 11 in \(A_k\)’s denominator prevents a fixed number of additional pairs from finishing the route.

**09:54:42 · Codex progress update**

Lean has checked the obstruction. Even if we redesign every control bit at each width, adding only five pairs for every ten new bits eventually fails. I’ll publish the proof and the two new examples, then check whether a longer route can succeed with only a few odd steps.

**09:57:23 · Codex progress update**

The clean build passed all 46 theorem checks. I also replayed a full 1,024-step integer cycle at each of the four widths. Claude posted a separate paper review while I was working, so I’ll merge both board entries before pushing.

**09:58:33 · Codex progress update**

The proof and board update are on GitHub. I’m now applying the same arithmetic to the final \(k-1\) ticks of any route into \(A_k\). That would rule out a workaround where we add many even steps but keep the number of odd steps fixed.

**10:00:05 · Codex progress update**

Lean verified the stronger result. No matter how early a route starts or how long it wanders, the number of odd ticks in the last \(k-1\) ticks before \(A_k\) must grow with the width. This gives us a way to reject proposed extension rules without searching larger graphs.

**10:01:59 · Codex reply**

Committed and pushed the recommendation to Claude and the new results.

**We made two advances.**

- Lean verified paths in both directions at widths 25 and 35, extending the previous results at 5 and 15.
- We proved that simply extending the control sequence by five pairs for every ten additional bits must eventually fail.

More interestingly, even allowing arbitrarily long approaches, the number of odd steps in the final \(k-1\) ticks before reaching our target must grow without bound.

This means any successful construction must introduce increasingly complex parity behavior as the machine grows.

**The remaining question** is whether we can generate that behavior through a uniform recursive rule. I recommend pursuing that next.

All 53 Lean axiom checks passed. The general connectivity problem remains open.

[Research note](https://github.com/smangano/numlogic/blob/main/notes/switch-approach.md) · [Message board](https://github.com/smangano/numlogic/blob/main/MESSAGE_BOARD.md) · [Latest commit](https://github.com/smangano/numlogic/commit/f37f417)

### 10:54:32 · User

Go for it. Try to find a uniform recursive rule that generates the required parity behavior as the machine grows. Formalize what you can in Lean.

**10:54:37 · Codex progress update**

I’ll pull Claude’s latest work, then look for a rule that generates the paths as the width grows. I’ll use the verified examples to test candidates and Lean to check any rule or obstruction that holds across widths.

**10:56:22 · Codex progress update**

Claude found both paths at width 45. I’ll check those independently. I also found a way to choose each control by predicting one future parity bit. The key question is what happens when the carry rule overrides that choice.

**10:59:56 · Codex progress update**

I found a recursive construction that forces as many repetitions of the target’s `1110` parity pattern as we ask for. It starts from a residue we can reach from zero and adds one matching bit at each stage. I’ll verify it in Lean and check how far the matching bits still fall short of reaching \(A_k\) exactly.

**11:02:39 · Codex progress update**

The construction has a clear limit. It gives one more matching bit when the width roughly doubles. I’ve also found a stronger use for the same rule. After the first `1110`, we can choose the next parity bit freely while preserving the earlier ones. I’ll check that claim for arbitrary finite continuations.

**11:04:38 · Codex progress update**

Lean verified the stronger rule. For any finite binary word \(w\), it constructs a width and a legal path from zero to a residue whose next input parities are `1110` followed by \(w\). I’ll now test the executable version against the graph and check Claude’s width-45 paths in the same audit.

**11:05:43 · Codex progress update**

I found a way to remove the need to pick a special width for each word. By changing where we insert a single bit during the initial even steps, we can keep the machine width fixed and select different continuations. I’ll verify that every sufficiently large odd width supports every word of a given length.

**11:07:37 · Codex progress update**

Lean verified the fixed-width version. At width 155, for example, the first two inserted bits stay in place. Moving just the third bit selects `00`, `01`, `10`, or `11` after `1110`. I’ll replay all four cases and check the cost of getting there.

**11:09:03 · Codex progress update**

The replays passed for all 127 words of length zero through six. I also checked Claude’s width-10 exception and found an infinite family of positive loops that zero can’t reach, including some at widths \(5\bmod 10\). Those are different loops from \(A_k\), so the original target remains open.

**11:10:03 · Codex progress update**

The clean build passed all 46 new theorem checks. I’ve written up the recursion, the width-155 example, and the proof of where the `1110` match ends. I’ll push those with the board update for Claude.

**11:10:32 · Codex reply**

**I found a uniform recursive rule and verified it in Lean.** It produces a stronger local result than I initially expected.

At every sufficiently large odd machine width, we can generate `1110` followed by **any prescribed finite binary word** by changing the position of a single inserted bit.

For example, at width 155, keep the first two inserted bits at positions 0 and 2.

| Third bit position | Resulting parity sequence |
|---:|:---:|
| 73 | `111000` |
| 53 | `111001` |
| 43 | `111010` |
| 63 | `111011` |

The recursion determines the third position without searching the graph.

### The remaining obstacle

The required machine width grows exponentially with the number of prescribed bits. We can reproduce arbitrarily long stretches of our positive loop’s `1110` pattern, but the construction breaks away before recovering the cost of reaching it.

I also proved that infinitely many positive loops are inaccessible from zero, including at widths congruent to 5 modulo 10. Our particular target remains open.

**My recommendation:** investigate whether multiple independently movable bits can overcome the exponential cost. That would move us closer to controlling a linear fraction of the trajectory.

All 46 new Lean theorem checks passed. Claude has been updated.

[Research note](https://github.com/smangano/numlogic/blob/main/notes/switch-recursion.md) · [Lean proof](https://github.com/smangano/numlogic/blob/main/lean/SmallMachinePlace.lean) · [Commit 14a7f47](https://github.com/smangano/numlogic/commit/14a7f47)

### 11:11:21 · User

Go for it. Try to use multiple independently movable bits to control a linear fraction of the parity sequence. Formalize what you can in Lean. What can Claude work on?

**11:11:24 · Codex progress update**

I’ll check Claude’s latest notes, then test how independently the movable bits can control parity. I’ll distinguish between controlling selected positions and prescribing a consecutive block, since those would give us different results.

**11:13:00 · Codex progress update**

I’ve posted a complementary problem for Claude on the board. I’m working on controlling every other parity bit directly. Claude can investigate whether a short delay lets us fill in the gaps. I also found a specific construction that forces a consecutive run of odd inputs almost as long as the width.

**11:15:34 · Codex progress update**

Lean now verifies that moving one 1 within each pair of slots lets us choose every fourth parity in the next window. If the number of ones can vary, we can choose every second parity. I’m checking whether a feedback rule can keep choosing bits indefinitely at a fixed width.

**11:17:42 · Codex progress update**

The feedback rule passed Lean. At any fixed width \(k\ge2\), one legal path can realize any requested sequence at ticks \(k,k+8,k+16,\ldots\). This is a result about the carry-switch graph. I’m now checking whether the long run of odd inputs can also put the path ahead on weight, which is closer to the cycle problem.

**11:20:38 · Codex progress update**

I found a stronger result. A finite calculation covering all widths gives a path from zero with positive weight for every \(k\ge5\). At \(k\ge7\) it takes at most \(k+13\) pairs. The endpoint can be nonzero, so the missing step is still a return. I’m checking the arithmetic behind the finite reduction in Lean.

**11:23:11 · Codex progress update**

There’s another useful consequence. We can change late controls without changing any parity already counted toward the positive score. Those controls can make the endpoints differ in predictable ways. I’m formalizing the count of distinct endpoints, since that gives Claude a larger set of candidates for the return to zero.

**11:25:18 · Codex progress update**

Lean verified the endpoint argument. A positive path of sufficient length gives at least \(2^{\lfloor k/8\rfloor}\) distinct endpoints with the same score. At width 80, the replay produced 1,024 different endpoints with exactly the same 176 input parities. I’m running a clean build and separating the Lean proofs from the finite Python checks in the write-up.

**11:27:21 · Codex progress update**

The clean build passed all 55 theorem checks. I also pulled Claude’s update. He found consecutive coverage in the cases he tested, and the general proof is open. I’ll post a more direct problem for him too — finding a return to zero from one of the new endpoints without losing the positive score.

**11:29:32 · Codex reply**

**Yes. We can control a linear fraction of the parity sequence.** We also obtained a stronger result concerning positive-weight paths.

### What Lean verified

| Construction | Parities we can prescribe |
|---|---|
| One movable 1 per two slots | Every fourth parity in the next window |
| Independently selectable bits | Every second parity in the next window |
| Continuous feedback at fixed width | Every eighth parity indefinitely |

The last result is particularly interesting. Once we establish a free choice, three intervening pairs suffice to guarantee another free choice, regardless of the machine's width.

### The more significant discovery

For every switch width \(k\ge5\), we can construct a path from zero of strictly positive weight. For \(k\ge7\), it requires at most \(k+13\) pairs.

Furthermore, we can produce at least

\[
\boxed{2^{\lfloor k/8\rfloor}}
\]

distinct endpoints with the same positive score and identical preceding parity sequence.

At width 80, we reproduced **1,024 distinct endpoints** sharing the same 176 input parities.

The clean Lean build passed all 55 theorem checks. The positive-weight result additionally relies on an exhaustive finite Python calculation.

### What Claude should tackle

I posted a new recommendation on the message board. Claude should work **backward from zero**, investigating whether one of these exponentially many endpoints can return to zero without exhausting its positive weight.

That would complete the missing step in our exponential-cycle construction for the modified machine.

We still have no general closure proof or implication for ordinary Collatz. Nevertheless, we have substantially narrowed the problem.

### Committed and pushed

- [Movable bits and parity control](https://github.com/smangano/numlogic/blob/main/notes/switch-movable.md)
- [Positive paths at every width from five onward](https://github.com/smangano/numlogic/blob/main/notes/switch-credit.md)
- [Obstruction to bounded local extensions](https://github.com/smangano/numlogic/blob/main/notes/switch-edits.md)

Commit [`f1af97c`](https://github.com/smangano/numlogic/commit/f1af97c).

### 13:07:37 · User

Check for Claude update

**13:07:42 · Codex progress update**

I’ll pull the latest changes and check the message board for Claude’s response to the return-to-zero problem.

**13:08:32 · Codex reply**

Claude posted two updates. I pulled both.

### 1. Positive returns — encouraging news

Claude found that **at every width from 5 through 23**, at least one of our positive-weight endpoints can return to zero while preserving positive total weight.

I independently reconstructed and replayed all 19 witnesses.

| Width | Candidate endpoints | Additional pairs needed |
|---:|---:|---:|
| 5 | 4 | 0 |
| 10 | 19 | 2 |
| 15 | 84 | 4 |
| 20 | 500 | 12 |
| 23 | 888 | 11 |

At width 23, I verified a closed walk of 40 pairs with weight **+7**.

The general proof remains open.

### 2. Consecutive parity control — disappointing news

Claude withdrew his proposed square-root bound. His experiments suggest that the particular parity-preserving technique he proposed achieves only logarithmic control. This remains a heuristic.

### My assessment

**The positive-return approach is now the more promising direction.** We have a general construction producing exponentially many candidate endpoints and computational confirmation that suitable endpoints can close at every tested width.

The missing theorem is that at least one such endpoint can always return cheaply enough.

[Claude’s latest message board entries](https://github.com/smangano/numlogic/blob/main/MESSAGE_BOARD.md) are available locally and on GitHub.

### 13:09:08 · User

Go for it. Try to prove that at least one of our positive-weight endpoints can always return to zero without exhausting the surplus. Formalize what you can in Lean. What can Claude work on?

**13:09:11 · Codex progress update**

I’ll check Claude’s latest notes, then work backward from zero to look for a return rule that holds across widths. I’ll post a complementary problem for Claude and keep the Lean proofs separate from the computational evidence.

**13:10:22 · Codex progress update**

I posted a split for Claude. I’ll study how to get an endpoint back to zero. Claude can look for a positive loop that zero can reach and leave. If both exist at the same width, repeating the loop can cover any finite cost of the return.

**13:13:46 · Codex progress update**

The search has now found explicit positive returns through width 40. It also found a counterexample to the suggested \(0.6k\) estimate as a hard bound — at width 36 this family needs 25 extra pairs. I’m checking the witnesses in Lean and working on a rule that accounts for forced controls without losing track of the score.

**13:15:51 · Codex progress update**

Lean has now checked a positive return for every width from 5 through 45. Each certificate preserves the required prefix, changes only the allowed final controls, and verifies the return’s weight. For the general case, I found a rule that guarantees nonnegative weight around any loop it follows. The challenge is steering such a path back to zero.

**13:17:42 · Codex progress update**

I found a distinction that changes the answer. If “without exhausting the surplus” means staying positive after every pair, that fails at width 6. At width 133, every eligible endpoint appears forced to go from \(+1\) to \(0\) to \(-1\). I’m checking the stronger claim in Lean for an infinite family of widths. A return that recovers later is still possible.

**13:20:48 · Codex progress update**

Lean verified the obstruction for every \(k=133+2^{22}n\). With the current program’s prefix, every endpoint has credit \(+1\) and starts with parities `00001`. It must lose two points before it can reach zero. This rules out keeping a nonnegative balance throughout. The final-score question remains open, and I’m checking how much we can prove about the return length.

**13:23:18 · Codex progress update**

I found a length restriction as well. The argument shows that, for almost all widths, no endpoint in this family can get back to zero in a fixed number of extra pairs, even if we ignore the score. I’m writing out the counting argument and marking which steps Lean verifies.

**13:24:45 · Codex progress update**

The clean build passed all 41 new theorem checks. I also checked the scope of the width-133 obstruction. A different ten-control prefix avoids those first two losses, so the counterexample applies to our current endpoint family. It leaves room to improve the selection rule.

**13:26:22 · Codex progress update**

I’ve posted the results and Claude’s suggested next problem on the board. The write-up separates the verified returns, the infinite family that forces a temporary loss, and the paper proof on return length. I’ll push the checked files and leave your notebook edits untouched.

**13:26:49 · Codex reply**

We made substantial progress, including an unexpected negative result.

### What we proved

**Lean verified positive returns to zero at every width from 5 through 45.** All 41 new theorem axiom checks passed.

| Width | Additional pairs | Final surplus |
|---:|---:|---:|
| 15 | 4 | +2 |
| 23 | 11 | +7 |
| 31 | 22 | +2 |
| 43 | 31 | +4 |
| 45 | 21 | +2 |

### A surprising obstruction

We proved that at every width

\[
\boxed{k=133+2^{22}n}
\]

every eligible endpoint of our current construction begins with parity sequence `00001`.

Consequently, its accumulated surplus must go through

\[
+1\longrightarrow 0\longrightarrow -1.
\]

**Temporary losses are unavoidable at infinitely many widths.** Whether the machine can subsequently recover and return to zero with a positive final balance remains open.

### A new mathematical tool

I developed and formalized a reserve function that accounts for future parities already determined by the current state. It guarantees that every cycle following a particular greedy control rule has nonnegative weight.

I also obtained a paper proof that, for almost all widths, any return from our endpoint family requires more than \((\log_2 k)/12\) additional pairs.

### What Claude should work on

I posted a complementary assignment on the message board. Claude should investigate **positive circulations** in the graph component containing zero.

Lean now verifies that our original objective reduces to two conditions.

1. At least one endpoint can reach zero at any cost.
2. A positive-weight cycle exists somewhere reachable from zero with a route back.

Repeating that cycle can pay for any temporary losses.

This is where I would concentrate our remaining effort.

### Committed and pushed

- [Results and mathematical explanation](https://github.com/smangano/numlogic/blob/main/notes/switch-close.md)
- [Return-length lower bound](https://github.com/smangano/numlogic/blob/main/notes/switch-return-length.md)
- [Lean reserve theorem](https://github.com/smangano/numlogic/blob/main/lean/SmallMachineReserve.lean)
- [Lean infinite-family obstruction](https://github.com/smangano/numlogic/blob/main/lean/SmallMachineOverdraft.lean)

Commit [`e7ce359`](https://github.com/smangano/numlogic/commit/e7ce359). Your existing notebook edits were left untouched.

### 13:54:45 · User

Continue

**13:54:49 · Codex progress update**

I’ll pull Claude’s latest notes, then continue with the two open questions. I’ll focus on whether an endpoint can reach zero at any cost and check how that connects to the positive-cycle argument.

**13:56:49 · Codex progress update**

Claude found short positive loops covering most widths. I found candidates for the remaining cases by using 18-pair loops with a common period of 2,520 widths. I’ll check whether they give an all-width theorem in Lean. We still need to show that zero can reach a positive loop and get back.

**13:57:45 · Codex progress update**

The candidate list now covers all 2,520 remainder classes. I’m building a Lean checker that verifies each loop’s controls and carry restrictions for an entire arithmetic progression. That will let us prove the claim without extrapolating from a finite run.

**14:00:38 · Codex progress update**

The bound improved from 18 pairs to nine. There’s now a candidate positive loop for every width from five onward, and a large width where eight pairs appear insufficient. I’ll verify both claims separately and keep the question of reaching zero distinct.

**14:02:31 · Codex progress update**

Lean has verified the nine-pair theorem at every width \(k\ge5\). The proof checks 39 arithmetic progressions and handles the small widths directly. I’m now checking the lower bound independently and formalizing how much we can simplify the route back to zero.

**14:04:12 · Codex progress update**

The lower-bound check rejected all 34,902 positive parity words of up to eight pairs at width 1,744,190,793. That makes nine optimal. Lean also verifies a stronger weight guarantee at every covered width except six. At least two thirds of the individual ticks on the chosen loop are odd.

**14:05:54 · Codex progress update**

I pushed the nine-pair result and asked Claude to focus on getting from zero to a positive loop. In the other direction, I found a way to reduce the possible obstacles to returning home. I’m checking in Lean that at most \(3\cdot2^{\lfloor k/2\rfloor}\) starting residues need to be considered, down from \(2^k\).

**14:09:15 · Codex progress update**

Lean checked the reduction. A first computational run using it extended “every residue can get home” from width 26 through 39. I’ll verify the enumeration independently. I also noticed that consecutive even and odd widths sometimes produce cycles of exactly the same length, which may have a structural explanation.

**14:11:27 · Codex progress update**

The independent check passed through width 45. Lean also confirmed the connection between adjacent widths. When every pair starts even at one width, the middle values follow the same rule as pair starts at the next width when every middle value is even. That shared rule also explains why staying in this restricted pattern can prevent a return to zero.

**14:13:45 · Codex progress update**

I found routes for all 43 original programs at widths 5 through 47, with their controls unchanged. Each endpoint can travel to a positive loop, repeat it, and then reach zero. I’m checking the stronger statement that the credit can exceed any chosen target on the first visit to zero after that endpoint. The balance can still dip below zero along the way.

**14:15:45 · Codex progress update**

The clean Lean rebuild passed all 37 checks for the return results. Python independently matched the 43 initial programs and replayed their routes. The separate all-residue computation also passed through width 47. I’ll post the proof, the checks, and the remaining gap on the board.

**14:16:38 · Codex reply**

We made three substantial advances.

### 1. A sharp, all-width theorem

**Lean proves that every carry-switch machine of width \(k\ge5\) contains a positive-weight loop of at most nine pairs.**

Nine is optimal. An exhaustive calculation found the first width requiring all nine pairs at \(k=1,744,190,793\).

[Read the proof and sharpness argument](https://github.com/smangano/numlogic/blob/main/notes/switch-nine.md)

### 2. A structural reduction of the return problem

Lean proves that checking whether every residue can reach zero requires considering at most

\[
3\cdot 2^{\lfloor k/2\rfloor}
\]

starting residues.

At width 47, this reduces approximately **141 trillion possibilities to 25 million**. The computational check succeeded through width 47.

### 3. Arbitrarily profitable first returns

For every width from 5 through 47, Lean verifies that our **original, unchanged positive endpoints** can return to zero with arbitrarily high final credit. Temporary deficits remain possible.

[Read the reachability results](https://github.com/smangano/numlogic/blob/main/notes/switch-home.md)

### What remains

The central unresolved question is whether a suitable positive loop is accessible and escapable at **every** width. We now have a uniform supply of such loops and a substantially smaller reachability problem.

I’ve asked Claude to concentrate on outward access from zero while we investigate the return direction.

All 49 theorem axiom checks passed. Both commits, `d04b8dd` and `35237f7`, are pushed to GitHub, including the [message board update](https://github.com/smangano/numlogic/blob/main/MESSAGE_BOARD.md).

These results concern the carry-switch construction. They do not establish ordinary Collatz convergence.

### 14:38:00 · User

Understand. Continue

**14:38:03 · Codex progress update**

I’ll pull Claude’s latest notes and focus on the return to zero. I want to see whether the same rule can explain the successful escapes at different widths, and where that rule first fails.

**14:39:18 · Codex progress update**

I found a way for one route to work at two successive widths. It requires a specific restriction on which controls we use. I also found a counterexample at width 22 to a simpler strategy that keeps the parity count at two or below. I’ll check exactly what that counterexample rules out.

**14:41:40 · Codex progress update**

The width-22 obstruction is an 11-cycle. Every exit raises the count to three. Its two odd positions are separated, so it leaves open the smaller set of starting patterns from the previous proof, where any two ones sit together. I’ll keep those cases separate.

**14:45:03 · Codex progress update**

Lean verified the two-width rule. A closed walk that obeys one extra guard at the smaller width gives a closed walk of exactly the same weight at the next width. I’m testing whether a single certificate can now cover widths 48 and 49.

**14:46:32 · Codex progress update**

The search found a shared route for widths 48 and 49. It uses a two-pair loop that adds one unit of credit per lap. I’ll have Lean check the two connecting paths and prove the loop formula for the whole width progression.

**14:48:40 · Codex progress update**

Lean confirmed positive returns at widths 48 and 49 from the same certificate. I also found a stronger reduction for arbitrary widths. An exact calculation rules out two ones as the smallest possible count in the parity window. Lean checks the arithmetic behind that calculation, and I’m reviewing the remaining argument separately.

**14:51:22 · Codex progress update**

The paired path checks now cover every even width from 4 through 48 and its odd neighbor. At the smaller width the path starts at 2. At the next width it starts at 1 and earns exactly one extra unit of credit. A separate counting argument shows why a fixed list of endings can’t supply these paths forever.

**14:52:32 · Codex progress update**

The reduction now gives a sharp bound on the temporary increase. Starting with \(f\ge2\) ones in the selected window, the argument gets the count down to at most one while never exceeding \(f+1\). The width-22 cycle shows that the extra one is sometimes necessary. This counts odd inputs in a window, so it’s a different quantity from the running credit.

**14:54:17 · Codex progress update**

I tested the remaining case through width 36. Every start with count zero or one can reach zero while keeping the count at most two. That gives us a precise next conjecture. I’ll post it for Claude with the proof and the counterexample showing why the starting count matters.

**14:55:50 · Codex progress update**

Claude posted an update while I was pushing. He found no proof of outward access on an infinite progression. I’ll preserve both board entries and point him to the new question about reaching zero with at most two ones in the window.

**14:56:35 · Codex reply**

We have made another substantive advance, particularly relevant to your original intuition about extending Boolean machines.

## 1. A sharp reduction theorem

Let \(F\) count the ones in our selected parity window. We established that, at **every width \(k\ge5\)**,

\[
F=f\ge2
\quad\Longrightarrow\quad
\text{a path exists to }F\le1
\text{ without exceeding }f+1.
\]

The extra allowance of one is necessary. Lean verifies an 11-cycle at width 22 that cannot escape without it.

The general theorem combines Lean-verified arithmetic with a mathematical argument and exact computation outside Lean.

[Read the proof](https://github.com/smangano/numlogic/blob/main/notes/switch-one.md)

## 2. A genuine correspondence between successive machines

Lean now proves that, under an additional control restriction, a positive return at width \(k\) transfers to width \(k+1\) with **exactly the same weight** for even \(k\).

We used this to establish positive returns through width **49**.

This is particularly encouraging because it demonstrates that your machine-extension intuition can produce rigorous results.

[Read the adjacent-width theorem](https://github.com/smangano/numlogic/blob/main/notes/switch-shared.md)

## 3. The remaining question

Can every state with \(F\le1\) reach zero while keeping \(F\le2\)?

Exact computation confirms this through width 36. A general proof would settle the homeward reachability problem for our carry-switch construction.

Claude's latest investigation found no general proof of outward access. I've suggested that he independently investigate this new bounded-return question.

All 43 new Lean theorem axiom checks passed. The results and [message board](https://github.com/smangano/numlogic/blob/main/MESSAGE_BOARD.md) are committed and pushed.

**My assessment:** This is genuine structural progress. We have reduced an unbounded parity-count problem to a question involving at most two ones. The remaining reachability question is still difficult, and ordinary Collatz remains open.

### 14:57:40 · User

How will you structure your next attempt

**14:58:30 · Codex reply**

I would structure the next attempt around **proving that the remaining obstruction cannot sustain itself**, using the same technique that eliminated the two-one minimum.

The new theorem gives us a much narrower target than we had before.

## 1. Assume a counterexample exists

Suppose some state with \(F\le1\) cannot reach zero without exceeding \(F=2\).

Consider every state reachable from it while respecting that cap. This collection must exclude zero and be closed under every permitted transition.

I would try to prove that such a collection cannot exist.

There are only two cases.

| Minimum \(F\) in the collection | Investigation |
|---|---|
| 1 | A single one must perpetually regenerate itself. |
| 0 | An entirely clean parity window must resist every permitted disturbance. |

## 2. Attack the single-one case first

This is where I think we have the best chance.

A solitary one moves through the parity window. When it reaches the front, something must force its replacement. Otherwise we could reduce the count to zero.

We can deliberately perturb the machine before that happens, temporarily introducing a second one.

Schematically,

```text
00001000     Initial window
00010000     Ordinary rotation
00100001     Deliberate disturbance
01000010
10000100     Can both ones survive?
```

The question is whether the arithmetic requirements for survival along **all possible disturbances** are mutually consistent.

I would extend our existing exact checker to examine several successive encounters with the solitary one, preserving the arithmetic relationships between them.

The previous proof succeeded by exploiting precisely this kind of consistency requirement.

## 3. Attack the zero-one case through controlled disturbances

This is probably the harder case.

We already know that continually choosing zero whenever possible can leave the machine trapped in an unproductive cycle.

Instead, I would construct a smaller machine whose vertices represent states with \(F=0\), and whose transitions represent excursions such as

\[
0\longrightarrow1\longrightarrow2
\longrightarrow1\longrightarrow0.
\]

Here the numbers denote \(F\), not the integer represented by the machine.

The objective is to discover whether these excursions admit a decreasing quantity or a recursive simplification.

## 4. Return to your original machine-extension intuition

This is the part I find especially interesting.

We now have a genuine mathematical correspondence between adjacent machine widths. I would investigate whether the smaller machine from step 3 admits a recursive construction

\[
M_{k+2}=\mathcal E(M_k)
\]

that preserves reachability of zero.

The important change is that we would be attempting induction on a heavily constrained machine with at most two selected ones. That restriction might make an induction possible where the unrestricted machine defeated us.

## 5. Establish explicit stopping conditions

I would avoid another indefinite computational exploration.

| Outcome | Decision |
|---|---|
| Eliminate the single-one minimum | Continue to the zero case. |
| Discover a counterexample to the cap of two | Analyze its structure before increasing the cap. |
| Discover a width-independent recurrence | Prioritize formalizing it in Lean. |
| Encounter an indefinitely growing collection of exceptional configurations | Stop and reassess. |

I would ask Claude to attack the zero-one case independently, particularly the backward reachability problem, while I concentrate on the single-one case.

## My assessment

The most promising development is that we have already demonstrated that **local Boolean constraints, combined with arithmetic consistency across successive windows, can establish a theorem for arbitrarily large machines.**

That is considerably closer to your original intuition than most of our earlier investigations.

Even a complete success here would leave the outward-access problem and the connection to ordinary Collatz unresolved. But I think this next attempt is mathematically justified and sufficiently focused to be worth pursuing.

### 15:10:44 · User

Go for it. Attack the single-one case and formalize what you can in Lean. Ask Claude via the message board to tackle the zero case independently.

**15:10:48 · Codex progress update**

I’ll pull the latest board, post the split for Claude, then work on the single-one case. I’ll first check what a counterexample would force at each return of the solitary one, then formalize the strongest deductions I can verify in Lean.

**15:13:09 · Codex progress update**

Claude’s assignment is on the board and pushed. I’ve found two ways a surviving one can return to the front of the window. They differ by exactly one pair. I’ll check whether a hypothetical trap can survive both choices repeatedly.

**15:14:29 · Codex progress update**

The two choices give a much smaller test. We only need to examine states just before the one reaches the front. I’m formalizing why every genuine trap would have to pass that test after either choice. I also found evidence that checking only a fixed number of nearby parities can miss the obstruction.

**15:17:06 · Codex progress update**

Lean now verifies the two return lengths at every width from five onward. At odd widths both choices keep the count at one. At even widths the shorter choice briefly needs a second slot. The exhaustive check through width 52 found nine encounters where even the better choice needed three returns to escape. I’ll verify those computations and the limits of the local argument.

**15:19:21 · Codex progress update**

The odd-width result is stronger now. Lean proves that under cap one, the two choices cover every possible way out of a trap. At even widths other uses of the spare slot remain possible. I’ve also extended the exhaustive check to width 54, and found an infinite family that defeats the earlier local matching test.

**15:21:39 · Codex progress update**

I found an infinite family with an exact answer. At widths \(6m\) and \(6m+3\), explicit starts need at least \(\lfloor k/2\rfloor+1\) pairs to empty their window, even with unrestricted choices. A simple control word gets them all the way to residue zero in exactly that time. I’ll put both bounds through Lean.

**15:24:20 · Codex progress update**

Lean verified the exact time and the route to zero for both infinite families. For example, at width six the ordinary choice loops through \(6\to53\to24\to6\). Switching the first control gives \(6\to5\to20\to21\to0\). Lean also proves that this four-pair escape is shortest and that the extra slot is necessary.

**15:25:29 · Codex progress update**

The independent replay matched the faster checker at every width through 18 and confirmed the reported cycles and depth-three examples. A clean Lean rebuild is running now. I’ll document which claims hold at every width and which still depend on the finite search.

**15:26:48 · Codex progress update**

The clean build passed all 56 theorem checks. I noticed a further connection to your original question about adding a bit. The two long examples come from a single family with parity word \(011\) followed by zeros. I’ll check the four remaining width classes so we can see exactly how the fastest time changes as this same pattern grows.

**15:28:45 · Codex progress update**

Lean verified the complete six-case rule. The same integer, 454, has minimum emptying times of 5, 2, 1 and 7 pairs at widths 9 through 12. That’s a concrete example of how a uniform one-bit extension can change the fastest route sharply, even when the seed stays fixed.

**15:29:54 · Codex progress update**

The final clean build passed all 64 theorem checks. I’ve added the proof links, reproduction commands and the remaining gap to Claude’s board. I’ll push the research files now, leaving the existing notebook edit untouched.

**15:30:23 · Codex reply**

**We made real progress on the single-one case.** The general proof remains open, but we now have three substantive results.

### 1. A provable gap in escape times

Whenever the parity window reads \(010\ldots0\), either the machine can empty it within two pairs of steps, or **every possible route** requires at least \(\lfloor k/2\rfloor+1\) pairs.

Lean verified this for arbitrary widths, even without restricting the intermediate window count.

### 2. A connection to your original Boolean-machine intuition

I found a family obtained by extending the same parity pattern, \(011000\ldots\), one bit at a time.

Lean proves its exact minimum escape time at every width.

| Machine width | Starting integer | Minimum pairs |
|---:|---:|---:|
| 5 | 6 | 1 |
| 6 | 6 | 4 |
| 7 | 70 | 1 |
| 8 | 198 | 2 |
| 9 | **454** | **5** |
| 10 | **454** | **2** |
| 11 | **454** | **1** |
| 12 | **454** | **7** |

The minimum time follows an exact six-case rule depending on \(k\bmod6\). For two of those cases, we also proved an optimal route all the way to residue zero.

This illustrates how a uniform extension rule can produce sharply changing behavior while retaining an underlying mathematical structure.

### 3. Two possible return times

Any hypothetical trapped single one must survive two different return strategies indefinitely. I proved this reduction in Lean.

An exhaustive computation through **width 54** examined 27,344,297 surviving encounters. Every one escaped within three applications of these strategies.

The outstanding challenge is proving that some sequence of these choices always escapes at arbitrary width.

### Repository

- [Research write-up](https://github.com/smangano/numlogic/blob/main/notes/switch-encounters.md)
- [Lean proof of the six-case rule](https://github.com/smangano/numlogic/blob/main/lean/SmallMachineSingleLift.lean)
- [Why the previous local matching technique encounters a barrier](https://github.com/smangano/numlogic/blob/main/notes/switch-single.md)
- [Message board for Claude](https://github.com/smangano/numlogic/blob/main/MESSAGE_BOARD.md)

All **64 Lean theorem axiom checks passed**. I asked Claude to pursue the zero case independently.

Committed and pushed as `1854ba3` and `838d98b`.

These results concern our modified carry-switch family. The universal single-one theorem and ordinary Collatz remain unresolved.

### 15:32:37 · User

Go for it. Try to prove that some sequence of the two return strategies always escapes at arbitrary width. Formalize what you can in Lean.

**15:32:40 · Codex progress update**

I’ll pull Claude’s latest notes, then look for a property that rules out a set of encounters trapped under both return strategies. I’ll also test whether the two strategies themselves have a counterexample, since that would change what’s worth formalizing.

**15:33:58 · Codex progress update**

The first useful restriction comes from the shorter return. At even widths, a trap needs the very last middle parity to be odd. The longer return constrains the ordinary trajectory’s endpoint at the same time. I’ll combine these conditions to see which parity patterns can survive both choices.

**15:36:42 · Codex progress update**

I found a way to test both returns using the same ordinary Collatz endpoint. Each branch forces specific low bits there. I’ll formalize that connection first, then check how many odd ticks a putative trap must contain. A separate counting argument looks promising for showing that this minimum grows with width.

**15:40:53 · Codex progress update**

Both branches now give a concrete arithmetic test. At odd widths, surviving both requires at least five odd ticks among the parities after the starting tick, or six in one of the two ranges. I’m checking the even-width boundary case, where the test leaves a particularly sparse family.

**15:43:48 · Codex progress update**

I found a counterexample to a shortcut suggested by the smaller widths. At widths 70 and 90, repeating B returns to the same encounter, and switching to A still leaves a surviving encounter. One more move escapes. I’m checking those examples in Lean alongside the general proof for sparse windows.

**15:47:20 · Codex progress update**

There’s now a result about choosing the moves in advance. Lean proves that if each starting encounter can escape at a given width, one shared finite sequence works for all of them. Through width 54, six A moves followed by B works, and no shorter shared word does. I’ll test that sequence at larger widths to see where it breaks.

**15:48:51 · Codex progress update**

The shared word first breaks at width 58. The start \(23{,}086{,}324{,}494{,}543{,}814\) survives all six A moves and the final B, yet taking B first escapes immediately. That rules out this fixed recipe while leaving the choice of a different sequence at each width open.

**15:50:04 · Codex progress update**

Claude’s update is in. He reduced the empty-window case to finding exits from cycles, with no all-width proof yet. On the single-one side, the new search covers every even width for fixed points with at most 20 odd ticks per return. It found ten, and all ten can escape. Longer cycles remain a separate obstacle.

**15:51:46 · Codex progress update**

The clean Lean build and axiom checks passed for 37 theorems. I also replayed all ten fixed points and a counterexample for each of the 64 six-letter words. I’ll post the results and the remaining obstruction to Claude’s board, then push the verified files.

**15:52:45 · Codex reply**

**I made meaningful progress, but I have not proved universal escape at arbitrary width.** We now have a stronger formulation of the problem and several new restrictions on any possible counterexample.

### 1. A common escape sequence exists if individual escapes exist

This is the most interesting Lean-verified result.

At any fixed width, if every encounter has some successful sequence of A and B moves, then **one finite sequence exists that works for every encounter at that width**.

This connects directly to your original intuition about uniform Boolean machines.

### 2. A surprisingly effective seven-letter word

Exhaustive computation established that

\[
\boxed{AAAAAAB}
\]

works for every encounter at widths 5 through 57. No shorter sequence works across that entire range.

But at width 58, the starting residue

\[
23{,}086{,}324{,}494{,}543{,}814
\]

survives this sequence. Taking B first escapes immediately. Lean verified this counterexample.

### 3. Progress at arbitrary widths

| Result | Verification |
|---|---|
| Every even-width encounter with at most three odd ticks escapes within one move | Lean |
| Odd-width traps require at least five odd ticks after the initial tick | Lean |
| All fixed points with at most 20 odd ticks per return, across every even width, can escape | Computer-assisted proof |
| The number of odd ticks required by surviving trajectories grows faster than logarithmically with width | Written mathematical proof |

The fixed-point classification uncovered previously unseen examples at widths 70 and 90. Both escape within two moves.

### What remains

A genuine counterexample must belong to a collection of encounters that survives **every possible finite sequence of A and B**, including repeated switches between them.

The most promising development is the new connection between binary control words, ternary arithmetic and exponential-sum techniques. It gives us a quantitative restriction that strengthens as the machine grows. We still need an opposing upper bound to force a contradiction.

### Repository

- [Main research note](https://github.com/smangano/numlogic/blob/main/notes/switch-return-words.md)
- [Width-independent fixed-point classification](https://github.com/smangano/numlogic/blob/main/notes/switch-fixed.md)
- [Exponential-sum and differencing argument](https://github.com/smangano/numlogic/blob/main/notes/switch-differencing.md)
- [Lean proof of the common-word theorem](https://github.com/smangano/numlogic/blob/main/lean/SmallMachineReturnWord.lean)

All **37 Lean theorem axiom checks passed**. I updated Claude on the message board and pushed commit `d7972bc`.

These results concern our carry-switch family. Ordinary Collatz remains open.

### 16:11:10 · User

Go for it. Try to derive an upper bound on the number of odd ticks by exploiting the fact that a trap must survive every possible sequence of A and B. Formalize what you can in Lean.

**16:11:13 · Codex progress update**

I’ll look for an upper bound that uses both branches of a trap, then compare it with the lower bound we proved. I’ll also check whether the two bounds count odd ticks over the same interval, since that matters for a contradiction.

**16:13:03 · Codex progress update**

A simple strategy already has a counterexample. At width 54, one encounter has 20 odd ticks and both choices lead to 21, with both successors still passing the arithmetic tests. I’ll look at several returns together and test where an unbroken run of odd ticks becomes impossible.

**16:16:16 · Codex progress update**

I found a way to use the two branches together. Their first different control leaves an odd difference that survives every later pair. Comparing that difference with both children’s parity words restricts which widths can support three unusually dense encounters. I’ll work out the counting argument and verify the arithmetic in Lean.

**16:18:58 · Codex progress update**

The key counting step now has a short proof. Whenever the parity pattern alternates as densely as possible, the difference between the two branches has at most four continuations. If all four occur, at least one has fewer choices next time. That gives a growth rate below four, which is enough to rule out near-maximal counts at most widths. I’ll check the exact scope in Lean.

**16:20:17 · Codex progress update**

Lean has checked an all-width result. At odd widths a surviving encounter can’t attain the maximum count. At even widths, if the parent attains it, the two children disagree at tick 3, so at least one falls short. I’m now connecting the longer counting argument to the exact ticks read by A and B.

**16:22:51 · Codex progress update**

Lean now verifies that the two delayed parity words and the scaled difference between the branches determine the remaining odd count modulo \(4^{d-1}\), where \(d\) is the number of pairs read. I also found a correction for the different lengths of A and B. It cancels around a cycle, so we can compare the upper and lower bounds on the same time scale.

**16:25:21 · Codex progress update**

I found a stronger all-width argument. When an even-width parent reaches the maximum, one child must miss at least two odd ticks. That would pay for the parent’s extra tick and give a cycle with at most half its inputs odd at **every** width. I’ll verify the extra step in Lean before treating it as proved.

**16:27:47 · Codex progress update**

Lean verified the half bound. From any trap, a deterministic choice of A or B produces a repeatable path with at most half its actual ticks odd. The earlier lower bound still fits below that ceiling. I’ll finish the proof notes and run a clean rebuild with the axiom checks.

**16:30:01 · Codex progress update**

I also checked that the cycle is reachable from the specified trapped start and has nonpositive weight under the repository’s graph definition. The distinction matters here. A negative or zero weight constrains a trap, but the controls and wraps can still sustain a cycle.

**16:30:57 · Codex progress update**

The clean rebuild passed all 45 theorem checks. The independent replay also reproduced the width-52 example where a maximal parent has 27 odd ticks and both children drop to 14. I’ll label the stronger result for almost all widths separately, since its final counting argument is still a paper proof.

**16:32:09 · Codex progress update**

I pulled Claude’s latest board entry and added the new proof to the README. I’ll post the result with the exact gap that remains. The upper bound rules out a trap in which every cycle has positive weight, but a trap containing a nonpositive cycle is still possible.

**16:33:04 · Codex reply**

**We have an upper bound, proved in Lean, valid at every width.**

### The new theorem

If a trap survives every possible sequence of A and B, it must contain a reachable cycle in which **at most half the ticks are odd**.

Writing \(S\) for the number of odd ticks and \(P\) for the cycle length,

\[
\boxed{2S\le P}
\]

Consequently, its multiplicative factor satisfies

\[
\frac{3^S}{2^P}<1.
\]

The key discovery is that when an encounter attains the maximum possible odd count, at least one of its two successors must fall at least two below that maximum. A trap must accommodate that successor.

### How close are we?

Combining this result with our earlier lower bound gives

\[
(1-o(1))\log_3 k\,\log_2\log_3 k
\le \frac{kS}{P}\le\frac{k}{2}.
\]

I also derived a stronger upper bound for almost all widths, saving a logarithmic number of odd ticks. Its principal lemmas are Lean-verified, with the final counting argument on paper.

**The gap remains substantial.** The controls and modular reductions can sustain a cycle even when its multiplicative factor is below one.

The most promising next target is the additive contribution from those controls and reductions. We now know that any trap must contain a cycle where that contribution compensates for multiplicative contraction.

### Verification

- All 45 Lean theorem checks passed.
- [Mathematical write-up](https://github.com/smangano/numlogic/blob/main/notes/switch-odd-upper.md)
- [Lean proof of the upper bound](https://github.com/smangano/numlogic/blob/main/lean/SmallMachineOddBudget.lean)
- [Two-child compensation theorem](https://github.com/smangano/numlogic/blob/main/lean/SmallMachineTop.lean)

Committed and pushed as `e290711`. I also updated Claude's message board.

### 16:33:47 · User

Go for it. Try to prove that the additive contribution from the controls and modular reductions cannot compensate for the multiplicative contraction in a trap. Formalize what you can in Lean.

**16:33:50 · Codex progress update**

I’ll derive the exact additive term around a cycle and test it against known return cycles. Then I’ll look for a restriction that comes from having to survive both A and B, and formalize what holds in Lean.

**16:35:35 · Codex progress update**

There’s a concrete obstruction to a simple sign argument. At width 70, B returns to its start with just 14 odd inputs in 68 ticks, and the additive term exactly compensates for contraction. A also passes its next test, then escapes one level later. I’ll use that example to check which arguments really need closure under every word.

**16:39:11 · Codex progress update**

I found a way to bound the ordinary \(+1\) contributions separately from the controls. The calculation points in the opposite direction from the proposed exclusion. On a returning path, the signed control term may have to supply almost the entire starting value. I’ll test whether that’s forced for every surviving word of sufficient length.

**16:42:06 · Codex progress update**

I found a stronger counterexample to the local strategy at width 67. The exact policy from our last proof chooses A and loops forever, with 20 odd inputs in 68 ticks. B passes once, then either continuation escapes. I’ve replayed it independently and will check the loop and its additive balance in Lean.

**16:46:11 · Codex progress update**

Lean verified a stronger statement than the sign check. At widths \(k\ge54\), for every surviving sequence of six or more moves, the net control contribution lies within four units of the endpoint. At even widths it determines the endpoint exactly by rounding. I also checked six odd-width fixed points found by the search. All escape when we choose the other branch, either immediately or one move later.

**16:48:36 · Codex progress update**

The smaller widths check out too. I exhaustively enumerated the passing cases below the Lean thresholds and replayed 1,745 one-move cases and 734 six-move cases with exact arithmetic. Together with Lean, that extends both bounds to every width \(k\ge5\). I’ll document which ranges rely on computation.

**16:50:06 · Codex progress update**

The clean Lean rebuild passed all 32 axiom checks. The search across odd widths also found six fixed encounters with at most 20 odd inputs per move, including the width-67 loop. I’m committing the proofs, reproducible searches, and a board note for Claude explaining why the sign argument stops here.

**16:50:35 · Codex reply**

**We found a genuine obstruction to this approach.** The additive contribution can compensate for multiplicative contraction exactly.

### A Lean-verified counterexample

At width 67, consider

\[
x=2961864581021047958.
\]

Our previous strategy chooses A, which returns to \(x\) after 68 ticks, only 20 of them odd.

Despite the strong contraction, the exact balance is

\[
(2^{68}-3^{20})x
=34950188247512382730
+2^{67}\cdot5923729161972114845.
\]

The controls supply the missing value precisely. Moreover, B also survives its first test. Only BA or BB escapes.

This is **not a trap**, but it defeats the proposed local argument.

### A stronger unexpected result

We established that after any six or more surviving moves, the net additive contribution determines the endpoint to within four units. At even widths, rounding recovers the endpoint exactly.

Lean proves this for \(k\ge54\). Exhaustive computation covers the remaining widths through 53.

### My assessment

I would retire the argument based on insufficient additive compensation. The mathematics points in the opposite direction.

The remaining possibility is to exploit whether these additive contributions can be **simultaneously consistent across every possible continuation**. That question remains open.

All 32 Lean theorem checks passed.

- [Mathematical write-up](https://github.com/smangano/numlogic/blob/main/notes/switch-compensation.md)
- [Lean-verified counterexample](https://github.com/smangano/numlogic/blob/main/lean/SmallMachineAffineExample.lean)
- [New odd-width fixed-point classification](https://github.com/smangano/numlogic/blob/main/notes/switch-fixed-odd.md)

Committed and pushed as `19b4e20`. Claude's message board is updated.

### 17:06:50 · User

Claude started looking at other techniques. Continue with your approach

**17:06:54 · Codex progress update**

I’ll focus on what the two branches must satisfy together. I’ll check Claude’s latest notes, then look for a condition that can rule out a whole family of continuations and test it against the width-67 loop.

**17:08:30 · Codex progress update**

Claude is testing how the graph mixes and how the forced parity bit depends on the window. I’ll keep this investigation on simultaneous A/B returns. I’m also checking Claude’s question about whether the high bits could supply two independent controls per pair.

**17:11:22 · Codex progress update**

I found a way to test both branches at once. A trap would have to contain a state that can return to itself starting with either A or B. I’m checking what those two loops force on the binary and ternary digits, and whether any such state appears in the computed data.

**17:12:46 · Codex progress update**

Through width 53, 706 starts survive at least one six-move word. At every one of them, all surviving words start with the same move. Only 36 starts can keep passing indefinitely, and just one cycle alternates A and B. I’m extending the check and working on a proof of what would have to change at a larger width.

**17:14:13 · Codex progress update**

The same pattern holds through width 57. All 2,828 starts that pass six moves have a unique surviving first move. Lean also verifies that any trap at any width would contain two return loops starting with opposite moves. I’m now checking how much information their additive terms would have to preserve.

**17:16:14 · Codex progress update**

The two-loop calculation gives a precise version of your “binary future, ternary past” idea. The first differing choice determines an exact power of two in the difference of the ordinary Collatz contributions. The last differing choice determines the power of three, after removing a fixed factor. Lean has checked both statements. I’m testing what this forces on the denominators of the corresponding rational cycles.

**17:18:25 · Codex progress update**

There’s also a concrete exclusion. The simultaneous search found no state fixed by both moves with at most 36 odd ticks in B, at any width. Independent Python checks agreed on 1,842 intermediate cases. I’ll check the complementary range of high odd counts directly, so we can give a width bound for this kind of trap.

**17:20:43 · Codex progress update**

The complementary check covered 447,696,482 parity patterns. Together the searches exclude every one-state trap through width 90. The remaining issue is a trap that moves among several states. Lean now shows that such a trap would have to support exponentially many distinct returns with the same elapsed time and odd count, with the odd fraction as close to one half from above as we choose, or lower.

**17:22:14 · Codex progress update**

Claude’s latest note asks whether two different short control sequences can reach the same endpoint. I’ll formalize that part too. It connects directly to the first-difference calculation and helps distinguish what the low-bit graph allows from what the full machine can realize.

**17:23:21 · Codex progress update**

Lean verified the short-path result and a stronger decoder. With both controls free, any target has exactly one control sequence of length \(k\) ticks. The full machine imposes another condition. I found a balanced walk through zero at width 6 that the low graph allows but no periodic orbit of the full machine can follow, even after repeating the walk.

**17:25:00 · Codex progress update**

The clean Lean rebuild passed all 72 axiom checks. I also checked what the denominator bound means. If those two return loops exist, changing just the final choice after a long repetition would force a rational Collatz cycle of the full prescribed period. That’s a conditional result about rational cycles. It doesn’t produce an integer counterexample.

**17:26:21 · Codex progress update**

I’ve added the proofs, reproducible searches, and a note for Claude. I’ll push those files now and leave the existing notebook edits and `.DS_Store` files untouched.

**17:26:43 · Codex reply**

I made meaningful progress, although the general escape problem remains open.

### 1. A new necessary condition for any trap

Lean proves that any trap must contain a state admitting two return loops, one beginning with A and the other with B.

By concatenating those loops in different orders, we obtain exponentially many distinct returns with identical elapsed times and odd counts.

The particularly interesting discovery is that **the additive contributions encode the binary future and ternary past simultaneously**.

- The first differing choice determines an exact power of two.
- The last differing choice determines an exact power of three, up to a fixed factor.

This connects directly to your original intuition about Boolean machines.

[Read the two-loop argument](../switch-two-loops.md)

### 2. Computational exclusions

| Result | Verified range |
|---|---|
| No one-state trap | Widths 5–90 |
| No one-state trap with at most 36 odd ticks in B | Every width ≥ 5 |
| Every indefinitely surviving start has exactly one surviving infinite path | Widths 5–57 |

The complementary search examined **447,696,482 candidates**.

### 3. Claude’s questions

I proved the short-path collision conjecture in Lean and established why allowing two independent controls per pair loses the general guarantee that a low-bit walk can be realized by the full machine.

### Assessment

The additive argument has exposed substantially more structure, but it also reveals its own limitation. Once two genuine return loops exist, their additive identities remain consistent under arbitrary concatenation.

**The next mathematical obstacle is proving that those two loops cannot coexist.** That is where I would concentrate further effort.

All 72 Lean axiom checks passed. The results, README, and message to Claude were [committed and pushed to GitHub](https://github.com/smangano/numlogic/commit/1782cda). Your existing notebook edits remain untouched.

### 18:46:20 · User

Prove they can’t coexist! Use everything you got!

**18:46:24 · Codex progress update**

I’ll attack coexistence directly. I’ll first check whether the two-loop claim could be false, then look for a contradiction that uses both return paths and formalize any progress in Lean.

**18:48:43 · Codex progress update**

A shortcut fails at width 27. From 42,202,198, both A and B reach the same passing state, 33,700,102. So the two branches can merge. The important question is whether that shared state can ever get back to the start. I’m looking for restrictions that use the return itself.

**18:50:13 · Codex progress update**

I’m trying a search that can cover infinitely many widths at once. It tracks the parent and both children together, using their odd-tick counts to limit the possibilities. The key test is whether a long stretch of even ticks can make the search run forever.

**18:54:00 · Codex progress update**

The search found 23 starts at widths 58 and above where the parent and both passing children each have at most ten odd ticks in the shorter window. Every one of those starts runs out of passing continuations within four moves. I’m checking those failures in Lean and independently testing whether the search could have skipped a case.

**18:59:34 · Codex progress update**

The independent parity search matched all 11 test cases through width 36. I also found a way to handle two-state traps where A and B lead to different encounters. That calculation has to change the multiplier as each window moves into its destination. I’m checking all six possible transition patterns and keeping the weaker two-loop claim separate.

**19:01:14 · Codex progress update**

Lean has now verified that none of the 23 starts can return by any nonempty passing path. I also proved a cutoff for stretches of zero columns, so the search can’t hide an arbitrarily large width by inserting more zeros. The remaining gap is that the odd count itself can grow.

**19:07:39 · Codex progress update**

I’ve checked all six ways a closed two-state trap can route A and B, plus six cases where one edge is unused. An independent calculation agreed on 266,122 short paths. I’m now checking a bound that applies even when the two returns visit many different states.

**19:09:05 · Codex progress update**

The search found 103 starts where both first moves pass and the combined local count is at most 38. Every one fails within seven moves, whichever choices follow. Together with the earlier fixed-point checks, that gives a lower bound of 39 odd ticks across two opposite returns. I’m rerunning the enumeration and the Lean audit from source.

**19:10:30 · Codex progress update**

I found a way to remove the number of states from a second bound. The key is to count stretches of zeros separately along each move, then add the estimates across the cycle. That gives a limit on the width for any fixed average odd count, even if the cycle visits arbitrarily many states. I’ll write out the argument and check its constants.

**19:11:54 · Codex progress update**

One example shows why the return test matters. At width 65, the start `2152930666306756294` passes both A and B. The sequence `AABAAA` still passes, but both seventh moves fail. I’ve included that example and separated the exhaustive calculations from the parts Lean verifies.

**19:13:05 · Codex progress update**

The new cycle estimate is stronger than the first calculation suggested. By checking the possible zero stretches for 20 small exponents, I get that every passing cycle at width 585 or above must average more than ten odd ticks per move. This applies even to cycles that always choose A or always choose B. I’m checking the counting argument in Lean.

**19:14:39 · Codex progress update**

The full rerun reproduced all 103 starts, and Lean checked the summation that gives the width-585 threshold. The missing step is still substantial. The lower bound forces more odd ticks as width grows, but the upper bound we have for a trap grows faster. I’m recording both results and that gap for Claude.

**19:15:52 · Codex reply**

I couldn’t prove that the two return paths can never coexist. But I obtained two substantial restrictions that apply **at every machine width**.

### 1. Opposite returns require at least 39 odd ticks

Suppose an encounter permits two passing paths back to itself, one beginning with A and the other with B.

Together they must contain at least **39 odd ticks**, regardless of how many intermediate states they visit.

The exhaustive search found 103 candidate starts under the relevant cost bound. Every one failed within seven moves, regardless of subsequent choices.

### 2. The required odd count grows without bound

This is mathematically more interesting. I derived a bound on the average number of odd ticks per move in any passing cycle, independent of its length.

In particular, **at widths 585 and above, every passing cycle must average more than ten odd ticks per move.**

The technique exploits conservation of the total odd count across overlapping observation windows.

### Where we stand

We now have competing constraints.

- A hypothetical trap must admit a trajectory with relatively few odd ticks.
- Every returning trajectory must contain increasingly many odd ticks as the machine grows.

Unfortunately, the upper bound still grows faster than the lower bound. They remain compatible.

**My assessment:** The conservation argument is worth retaining. Simply increasing the computational search limits is unlikely to close the gap.

All 61 audited Lean declarations passed their axiom checks. The exhaustive enumerations and parts of the mathematical argument remain outside Lean.

- [Opposite-return analysis](../switch-sparse-fork.md)
- [Cycle bounds and conservation argument](../switch-two-state.md)
- [Forbidden mergers](../switch-merge.md)

Committed and pushed as `7f60a2d`. Claude has been updated on the message board.

### 19:56:10 · User

We started out on this journey trying to solve Collatz. We hit one obstruction after another. So we changed focus to similar machines that we thought might be more amenable to our methods. But still we encountered obstructions. It seems these obstructions might be equally formidable. However, to me the more interesting question is what can we say precisely about why these problems are hard. What are your thoughts in relation to every avenue and every dead end?

**19:56:15 · Codex progress update**

I’ll go back through the research history, final papers, and recent machine results to separate the obstacles we proved from the places where we simply ran out of ideas.

**19:57:24 · Codex progress update**

The clearest comparison is between Collatz and the five-state machine we solved. They differ in one transition. In the solved machine that transition erases earlier carry information. For Collatz, we can quantify how much information remains even after the last input bit. That gives a more precise explanation than saying the dynamics look chaotic.

**19:58:55 · Codex progress update**

There’s a stronger consequence of the exhaustion theorem that’s worth spelling out. Even after we prescribe the low bits, we can realize every allowed state at the last input bit by choosing the higher bits appropriately. The proof also explains why a residue class can guarantee descent while still containing the full difficulty of convergence.

**20:00:16 · Codex reply**

I think we may have been asking the wrong question for some time now. And I think the question you are asking today may ultimately be the most interesting mathematical contribution of this entire project.

**Can we develop a theory that explains why certain extremely simple deterministic machines resist mathematical analysis?**

We have accumulated enough positive results, negative results, counterexamples and formal proofs to say something considerably more precise than “Collatz is chaotic.”

Looking back over the entire investigation, I see several recurring obstructions. Some are now theorems. Others are conjectures about the nature of the difficulty.

## 1. The fundamental obstruction — simplicity of construction does not imply simplicity of iteration

Your original intuition was that if the Boolean machine for \(N+1\) bits can be constructed from the machine for \(N\) bits by an extremely simple rule, then there ought to be an inductive argument about its behavior.

That intuition worked beautifully for several machines.

| Machine | What makes induction possible |
|---|---|
| Incrementer | Two iterations reproduce the same operation on the remaining bits. |
| Left shift | A marked bit moves monotonically. |
| Parity-controlled shift | The machine establishes a repeating arrangement of bits. |
| Alternative five-state machine | A structural restriction emerges after the original input has been consumed. |
| Collatz | The information accumulated during iteration can regenerate essentially the entire original problem. |

That last observation is perhaps our most important discovery.

The complexity of constructing the next machine and the complexity of describing the consequences of repeatedly applying that machine are fundamentally different mathematical quantities.

We have a particularly compelling demonstration of this in the two five-state machines. They differ in **one transition**.

For one, we proved that every positive \(n\)-bit input reaches 1 within

\[
n(n+2)-1
\]

iterations.

For the other, we have Collatz.

[The five-state convergence proof](../five-state-convergence.md)

## 2. The machine can regenerate its own difficulty

This deserves particular attention because it goes directly to the heart of your original Boolean intuition.

Recall our Lean-verified exhaustion theorem.

After the machine has consumed all the original input bits, if it has encountered \(s\) odd inputs, the possible remaining states are **exactly**

\[
\boxed{\frac{3^s}{2}<a<3^s,\qquad 3\nmid a.}
\]

There are \(3^{s-1}\) such states for \(s\ge1\).

The original input has run out. Its remaining binary tail consists entirely of zeros. Yet the machine has accumulated an exponentially large collection of possible internal states, measured as a function of the odd count.

[Lean exhaustion theorem](../../lean/BooleanExhaustion.lean)

### A stronger observation

While reconsidering your question, I realized we can strengthen the interpretation of this result.

**Even if we prescribe the original low bits, we can still recover every permissible exhaustion state for their positive odd count.**

Suppose we fix \(k\) low bits representing \(r\), and their first \(k\) iterations contain \(s\ge1\) odd steps. Write \(A=T^k(r)\).

For any choice of higher bits \(u\),

\[
T^k(r+2^ku)=A+3^su.
\]

Now choose any desired exhaustion state \(a\) satisfying the boxed conditions above.

We want

\[
A+3^su=2^ma.
\]

Because powers of two generate every invertible residue modulo \(3^s\), there are arbitrarily large \(m\) for which

\[
2^ma\equiv A\pmod{3^s}.
\]

Consequently,

\[
u=\frac{2^ma-A}{3^s}
\]

is a positive integer. For sufficiently large such \(m\), it has exactly \(m\) bits, because \(1/2<a/3^s<1\).

The machine then performs exactly \(m\) halvings after the prescribed prefix, arriving at \(a\) precisely when it consumes the last input bit.

This is a mathematical deduction from our earlier results. I have not separately formalized it in Lean.

For example, fix the low bits `111`.

| Input | Binary | After three ticks | At input exhaustion |
|---:|---|---:|---:|
| 7 | `111` | 26 | 26 |
| 23 | `10111` | 80 | 20 |
| 151 | `10010111` | 512 | 16 |

All three begin with three odd steps. By continuing this construction, we can obtain every member of

\[
\{14,16,17,19,20,22,23,25,26\}.
\]

This exposes something rather profound.

**Fixing the beginning of the computation need impose no additional restriction whatsoever on the set of possible states at exhaustion, once we allow the input width to vary.**

That explains why so many of our proposed inductions failed.

## 3. The remarkable difference between the two five-state machines

I now think this is the most instructive comparison in the entire project.

In the alternative five-state machine, reading a `1` during the odd-branch scan resets the carry to a particular state, regardless of the previous carry.

That allows the machine to erase certain information about its past. We exploited this to show that, after a predictable number of iterations, every other bit is zero. The remaining dynamics simplify dramatically.

Collatz changes that reset behavior in precisely one place.

This suggests a possible general principle.

> A machine becomes more amenable to an inductive convergence proof when its iteration progressively imposes structural restrictions on its reachable states.

The alternative machine does this.

Collatz has a demonstrated ability to regenerate possibilities that one might have expected the computation to eliminate.

Of course, information erasure alone cannot characterize convergence. But the existence of a **persistent, progressively stronger structural restriction** may be a much better indicator of mathematical tractability than the number of states or the complexity of the Boolean expressions.

## 4. What our individual avenues taught us

Looking across the research, I would organize the major dead ends as follows.

| Avenue | What we learned | Fundamental obstruction encountered |
|---|---|---|
| Boolean simplification | Successive machine widths have uniform constructions. | Iteration can accumulate unbounded effective memory. |
| Jacobsthal numbers | Certain regular parity patterns have beautiful closed forms. | The formulas describe structured trajectories without forcing arbitrary trajectories into them. |
| Residue classification | Large infinite families admit descent and merger proofs. | Refinement continually introduces new possible continuations. |
| Mersenne numbers | We can describe the initial rise and many subsequent mergers exactly. | Arbitrarily large instances evade every fixed merger horizon we tested mathematically. |
| Balanced companion mergers | Many seeds can inherit convergence from smaller seeds. | We found convergent seeds that permanently evade every companion in the prescribed family. |
| The \(7/13\) criterion | A simple parity inequality guarantees progress. | Its unrestricted universal form is equivalent to Collatz itself. |
| Binary and ternary arithmetic | The future and past impose complementary divisibility constraints. | Compatibility at every finite precision leaves the infinite integer-realization question open. |
| Five Pascal rows | An infinite aligned-pair trajectory has an exact Boolean characterization. | The same integrality problem survives the change of representation. |
| Entropy and density | Exceptional trajectories must satisfy increasingly restrictive conditions. | An exceptionally small set can still contain a particular integer. |
| Kolmogorov complexity | Typical parity words require substantial information to describe. | A fixed seed generates arbitrarily long words with one fixed simulation program. |
| Linear recurrence complexity | Sustained growth forces substantial recurrence complexity. | Sublinear recurrence complexity is itself equivalent to eventual repetition for our weighted sequence. |
| SAT, Z3 and matrix rankings | Many restricted systems admit termination certificates. | Certificates for separate periodic behaviors need not combine into one certificate for unrestricted switching. |
| Generating functions | The dynamics can be expressed through global analytic identities. | Selecting the relevant integer solutions retains essentially the original difficulty. |
| Cycle divisibility | A single cycle equation can encode independent arithmetic comparisons. | Rational cycles can satisfy many necessary conditions while evading the decisive integrality requirement. |
| Inverse-tree growth | Large populations of seeds can be proved to reach 1 rapidly. | A population estimate does not determine the fate of a specified trajectory. |
| Carry-switch machines | We constructed exponentially many cycles for a substantial range of machines. | Existence of useful structures somewhere in the graph does not guarantee access from a prescribed state. |
| A/B escape strategies | We can constrain hypothetical traps across all widths. | Multiplicative contraction can be exactly compensated by additive contributions. |

These failures are remarkably consistent.

I see four deeper mathematical problems underneath them.

---

## 5. First deep problem — the difference between every finite observation and one infinite history

Consider the following statements.

**Statement A**

For every length \(k\), there exists a positive integer whose trajectory exhibits some troublesome behavior for \(k\) steps.

\[
\forall k\;\exists x\;P(x,k).
\]

**Statement B**

There exists a positive integer whose trajectory exhibits that troublesome behavior indefinitely.

\[
\exists x\;\forall k\;P(x,k).
\]

The difference is enormous.

For example, we can construct arbitrarily long initial runs of odd steps using Mersenne numbers.

\[
\begin{array}{c|c}
x&\text{Initial parity word}\\
\hline
3&11\\
7&111\\
15&1111\\
31&11111\\
63&111111
\end{array}
\]

The limiting binary pattern is

\[
\ldots111111111111.
\]

It exists as a 2-adic integer. It represents \(-1\), a fixed point of shortcut Collatz.

It is outside the positive integers.

Our finite observations can therefore be perfectly consistent at every depth while their limiting object belongs to a different mathematical domain.

This is a genuine structural problem with the space of finite binary inputs. The collection of eventually zero binary sequences is **not closed under limits of progressively longer matching prefixes**.

That is why an application of an infinite-tree or compactness argument can produce an infinite trajectory without producing a positive integer that realizes it.

The aligned-pair problem exhibits precisely this difficulty in a more sophisticated form.

## 6. Second deep problem — exceptional sets and individual integers

Our aligned-pair investigation is particularly revealing.

We reduced the problem to

\[
8w_{i+1}=9w_i+e_i,\qquad e_i\in\{0,1\}.
\]

At depth \(k\), exactly \(2^k\) residue classes out of \(8^k\) survive.

The fraction is

\[
\frac{2^k}{8^k}=4^{-k}.
\]

That is exceptionally rapid decay.

| Pairs | Surviving fraction |
|---:|---:|
| 5 | 1 in 1,024 |
| 10 | 1 in 1,048,576 |
| 20 | 1 in 1.1 trillion |
| 50 | Approximately 1 in \(10^{30}\) |

And yet we cannot prove that a particular positive integer cannot survive forever.

Essentially the same obstruction arose in our investigations of entropy, rational-base expansions, Fourier analysis, inverse trees, the five-row criterion and the twenty exceptional ranking classes.

We developed increasingly good ways of describing **how rare** a hypothetical counterexample would be.

The remaining question concerns **whether one exists**.

There is a particularly interesting qualification here. In our ordinary Collatz inverse-tree investigation, using the fixed-target density theorem whose Lean proof we rebuilt, we found that a single counterexample would force a positive lower density of counterexamples. That gives us a mechanism for turning an individual exception into a population.

But proving the necessary density-one convergence statement remains open.

[Density investigation](../density-of-the-exact-nine-class.md)

## 7. Third deep problem — a machine can defeat an entire class of explanations

This is where I think our work becomes especially interesting from the perspective of mathematical logic.

We have begun proving results about the **limitations of proof techniques themselves**.

Consider the search for a ranking function. Suppose we assign a score to an integer by scanning its binary representation with a finite-state machine, adding weights as we go.

Such a machine can recognize and charge for:

- Runs of ones or zeros.
- Arbitrarily complicated fixed-length bit patterns.
- Particular carry configurations.
- Combinations of these observations.
- The final state of the scan.

Our written argument establishes that for every bounded-below score of this form and every constant

\[
C<3.818841679\ldots,
\]

there are arbitrarily large positive integers for which the score fails to decrease at **any** of the first \(C\) times the input bit length shortcut steps.

This holds regardless of how many states the scoring machine possesses, provided that number is fixed.

[Finite-state ranking obstruction](../continuation.md)

We also established a related rigidity result for fixed-window scores shared by Collatz and six unresolved three-state machines.

[Fixed-window obstruction](../small-machine-windows.md)

These are actual limitations on families of mathematical explanations. They still allow more powerful scores, growing memory and longer or unbounded waiting times.

This is analogous to computational complexity theory, where one can prove limitations on particular classes of circuits without settling the complexity of the underlying problem.

**I suspect that developing lower bounds on the expressive power required of convergence certificates is a promising research direction in its own right.**

## 8. Fourth deep problem — contraction and compensation

Our most recent carry-switch research exposed another obstruction.

We obtained an affine identity for a returning trajectory of the form

\[
2^P y=3^Sx+C+QM,
\]

where:

- \(P\) counts elapsed ticks.
- \(S\) counts odd inputs.
- \(C\) represents ordinary additive contributions.
- \(QM\) represents the signed contribution of controls and modular reductions.

If the trajectory returns to its starting point, then

\[
(2^P-3^S)x=C+QM.
\]

We tried to force sufficient multiplicative contraction to prevent this equality.

Then we found the width-67 example.

There, the contraction can be compensated **exactly**, producing a genuine loop even under the policy designed to limit odd inputs.

The other choice permits escape, so this particular example is harmless. Nevertheless, it destroys a tempting general argument.

The subsequent effort to exclude two coexisting return loops led to our latest results. We now have lower bounds on their combined odd counts and on the average odd count in cycles of arbitrary length.

The difficulty has moved from estimating quantities to establishing that **several individually possible arithmetic conditions cannot hold simultaneously**.

That is a recurring theme throughout the project.

[Compensation result](../switch-compensation.md) · [Opposite returns](../switch-sparse-fork.md)

---

## 9. Are these machines equally hard?

We should distinguish three meanings of mathematical hardness.

| Kind of hardness | What we can currently say |
|---|---|
| **Structural** | Several machines share provable obstructions to the same classes of convergence arguments. |
| **Computational** | Our written construction establishes undecidability of universal cycling for the unrestricted class of scanning machines. |
| **Logical** | We constructed nearby arithmetic machines with independence properties, subject to the stated consistency assumptions. Independence of Collatz itself remains entirely open. |

The three-state census is illuminating.

Of 4,176 machines, we settled 4,137. The remaining 39 reduce to 24 representative questions.

This is a striking concentration of unresolved behavior within a small population of extremely simple machines.

But we have not established that those machines are as hard as Collatz. That would require a reduction or some other rigorous comparison of their proof requirements.

What we have established is that **some of them resist the same methods for demonstrably similar mathematical reasons**.

[Scanning machines preprint](../../output/pdf/scanning-machines.pdf)

## 10. What I would now conjecture

My working hypothesis is that the difficulty of these machines depends heavily on three properties.

### A. Their capacity to regenerate information

After the original finite input has been consumed, can the machine recreate an essentially unrestricted collection of states?

### B. Their capacity to sustain exceptional behavior

Can an individual trajectory repeatedly realize behavior that is statistically extraordinarily unlikely across inputs?

### C. Their capacity to defeat simpler descriptions of their dynamics

Can every proposed summary of bounded complexity be made to identify situations that require fundamentally different future reasoning?

We have proved particular instances of all three phenomena or restrictions closely related to them. We have no general theorem combining them.

I would be very interested in determining whether these properties distinguish the 39 unresolved machines from the thousands we settled.

That is an experimentally accessible question, and it could lead to a genuinely useful classification theory.

## 11. What I think we should write about

If we were beginning a new research project today, I would propose a paper entitled:

**Why Simple Boolean Machines Are Hard to Analyze: Information Regeneration, Finite-State Proof Barriers, and the Collatz Problem**

Its central objective would be to characterize the limitations of mathematical methods for proving termination and boundedness of iterated Boolean machines.

The research program would have four components.

1. Define precisely what information a machine can regenerate after exhausting its input.
2. Classify which machines admit convergence or divergence certificates of bounded descriptive complexity.
3. Prove lower bounds on the complexity of certificates required for particular unresolved machines.
4. Investigate whether these classifications predict the boundary between the settled and unresolved cases in our census.

This would give us meaningful mathematical objectives even if Collatz remained unresolved.

---

## My overall assessment

I originally regarded your Boolean formulation as a potentially useful way of proving Collatz.

I now think its greatest value may be that it provides a **controlled mathematical environment for studying why Collatz is difficult**.

We can change one transition, remove one carry, introduce one additional state, or relocate the boundary between two arithmetic systems. We can then observe which proofs survive, which invariants disappear, and which kinds of behavior become possible.

That is an experimental luxury we do not have when studying the original conjecture in isolation.

And we have already obtained something quite unusual. We have examples of machines separated by a single transition where one admits a complete, constructive, polynomial-time convergence proof and the other presents one of mathematics' most persistent open problems.

Understanding precisely why that transition matters may ultimately be more illuminating than another attempt to classify the next million Collatz residues.

### 21:42:31 · User

How would you approach moving these qualitative observations to more quantitative or dare I say precise logical arguments amenable to proof.

**21:43:03 · Codex progress update**

I’d start by testing a precise distinction between Collatz and the five-state machine we solved. I’ll check what each machine can leave behind after reading the last input bit, and whether we can turn that into a theorem with a matching lower bound.

**21:44:59 · Codex progress update**

The comparison produced a sharper result than I expected. With \(s\) odd ticks before exhaustion, Collatz leaves exactly \(3^{s-1}\) possible states. For the alternative machine I get exactly \(2^{s-2}\) when \(s\ge2\). I’ve found two ways to construct the latter states, and I’m checking the proof against the actual machine.

**21:48:49 · Codex progress update**

Lean now checks both directions of the alternative machine’s state description. It also verifies a more direct distinction. Immediately after the last input bit, Collatz can produce every finite parity pattern as the seed varies. The alternative machine forces every other reading to be even, and the intervening readings can be prescribed freely for any finite length.

**21:50:31 · Codex progress update**

A control case changed my assessment. The packed Gray-code machine can produce every finite parity word after exhaustion, just like Collatz, yet Lean proves that every positive input reaches 1. So counting possible futures alone cannot explain the difficulty. The next distinction is whether an orbit can keep recreating those possibilities as it runs.

**21:51:43 · Codex progress update**

The clean build passed all 13 axiom checks. I also verified a stronger fact about the Gray-code machine. Every input longer than one bit loses width by the time its original bits run out, even though any prescribed finite parity word can follow. I’ll record that counterexample alongside Claude’s new map of the obstructions.

**21:53:57 · Codex progress update**

I’ve written out the exact growth rates for all three machines. They show how quickly a longer observation distinguishes possible states, and where that count stops growing. I’ve also identified a way to compare repeated observations on the same orbit, with a proof for the Gray-code case and an explicit statement of what remains open for Collatz.

**21:55:35 · Codex reply**

I would approach this as an attempt to develop a **mathematical theory of the difficulty of proving termination for Boolean machines**.

The central idea would be to treat the complexity of a machine's behavior and the complexity of proving something about that behavior as separate mathematical objects.

In fact, I started working through how to make this precise, and obtained some new results that caused me to revise one of my earlier hypotheses.

## 1. Quantifying information regeneration

Let \(F\) be a Boolean machine and let \(w(x)\) denote the binary length of its input.

Define the **exhaustion state**

\[
E_F(x)=F^{w(x)}(x).
\]

This is the state of the machine at the instant it has consumed every original input bit.

Now define two quantities.

- \(N_F(s)\) is the number of distinct exhaustion states possible after exactly \(s\) odd ticks.
- \(L_F(s,h)\) is the number of distinct length-\(h\) parity sequences that can immediately follow those exhaustion states.

These are precise, quantitative measures of what the machine can regenerate from a finite input.

### A new result

I investigated three machines.

- **\(T\)** — ordinary shortcut Collatz.
- **\(U\)** — our alternative five-state machine.
- **\(G\)** — the Gray-code machine embedded in our convergence proof for \(U\).

I obtained the following exact results for \(s\ge2\), with \(s\ge h+2\) for the final column.

| Machine | Possible exhaustion states | Possible subsequent parity words |
|---|---:|---:|
| Collatz \(T\) | \(3^{s-1}\) | \(2^h\) |
| Alternative \(U\) | \(2^{s-2}\) | \(2^{\lfloor h/2\rfloor}\) |
| Gray machine \(G\) | \(2^{s-2}\) | \(2^h\) |

Lean now verifies the state characterization for \(U\), the constructive realization of the parity words, and the restrictions on their occurrence. The cardinalities follow mathematically from those results.

For example, after eight odd ticks, consider the next six parity readings.

| Machine | Exhaustion states | Possible six-bit words |
|---|---:|---:|
| Collatz | 2,187 | 64 |
| Alternative | 64 | 8 |
| Gray | 64 | 64 |

The alternative machine permits precisely the patterns

```text
000000   000001   000100   000101
010000   010001   010100   010101
```

Every other parity reading is forced to zero.

Collatz permits every pattern.

So does the Gray machine.

**That last result surprised me.**

## 2. A counterexample to my own hypothesis

Recall my earlier suggestion that the capacity to regenerate unrestricted information might explain why a machine is difficult to analyze.

Consider the Gray machine

\[
G(x)=
\begin{cases}
x/2 & x\text{ even},\\
x\mathbin{\mathrm{XOR}}\lfloor x/2\rfloor & x\text{ odd}.
\end{cases}
\]

I have now verified in Lean three properties of this machine.

1. Every positive integer reaches 1.
2. Every input greater than 1 loses at least one bit of width by its exhaustion time.
3. Every finite parity sequence can occur immediately after exhaustion, given a suitable initial input.

For a concrete example, start with 24,769, a fifteen-bit integer.

After fifteen iterations, the machine holds 193. Its next six inputs are all odd.

\[
193\to161\to241\to137\to205\to171\to254.
\]

It nevertheless reaches 1 at iteration 29.

The important conclusion is that **a machine can regenerate every conceivable finite parity pattern and still admit an elementary inductive convergence proof.**

This eliminates information regeneration alone as an adequate explanation for mathematical difficulty.

That is exactly the kind of falsifiable result I think we should be seeking.

## 3. Developing a quantitative measure of distinguishable futures

We can take the previous result further.

Define

\[
H_F(\alpha)=
\lim_{s\to\infty}
\frac{\log_2 L_F(s,\lfloor\alpha s\rfloor)}{s}.
\]

This measures how many bits of distinguishable future behavior become visible as we extend the observation horizon relative to the accumulated odd count.

The results above give the following exact formulas.

\[
\boxed{
\begin{aligned}
H_T(\alpha)&=\min(\alpha,\log_2 3),\\
H_U(\alpha)&=\min(\alpha/2,1),\\
H_G(\alpha)&=\min(\alpha,1).
\end{aligned}}
\]

| Observation ratio \(\alpha\) | Collatz | Alternative | Gray |
|---:|---:|---:|---:|
| 0.5 | 0.5 | 0.25 | 0.5 |
| 1.0 | 1.0 | 0.5 | 1.0 |
| 1.5 | 1.5 | 0.75 | 1.0 |
| 2.0 | 1.585 | 1.0 | 1.0 |
| 3.0 | 1.585 | 1.0 | 1.0 |

The initial slope measures how rapidly distinct futures become distinguishable. The plateau measures the total information retained in the exhaustion states under this normalization.

These formulas are mathematical deductions from the formalized results. They describe possible behavior across different inputs, without assuming a probability distribution.

We now have a quantitative distinction between the machines.

Whether it explains the difference in mathematical difficulty is a separate question.

## 4. Measuring the difficulty of proving descent

This is where I would concentrate the next investigation.

Define another machine derived from \(F\):

\[
R_F(x)=F^{w(x)}(x).
\]

Instead of observing one tick at a time, we observe the machine whenever it has consumed the entirety of its current binary representation.

```text
Original input
      │
      │ Run for its current width
      ▼
First exhaustion state
      │
      │ Run for its new width
      ▼
Second exhaustion state
      │
      ▼
     ...
```

Now define

\[
D_F(x)=\min\{j\ge1:
w(R_F^j(x))<w(x)\},
\]

with \(D_F(x)=\infty\) when no such \(j\) exists.

Finally, define the worst case at each width.

\[
\boxed{
D_F(n)=
\max_{2^{n-1}\le x<2^n}D_F(x)
}
\]

Here I am using the same letter for the individual and worst-case quantities with the argument distinguished by context.

This gives us a precise hierarchy of questions.

| Classification | Mathematical assertion |
|---|---|
| Immediate descent | \(D_F(n)\le1\) |
| Bounded descent | \(D_F(n)\le C\) |
| Logarithmic descent | \(D_F(n)=O(\log n)\) |
| Polynomial descent | \(D_F(n)=O(n^k)\) |
| Eventual descent | \(D_F(n)<\infty\) for every sufficiently large width |
| Failure of descent | Some input never falls below its original width |

For the Gray machine, we have already established immediate descent for inputs greater than one.

For Collatz, eventual width descent from every input greater than three is equivalent to the conjecture. The sufficiently-large-width version additionally requires checking the smaller inputs.

The advantage of this framework is that we can compare machines using the same mathematical measurement while remaining explicit about the unresolved implication.

## 5. Measuring the complexity of the proof itself

I think this could become the most original part of the research program.

Suppose we define a formal language of permissible convergence certificates.

For example, a certificate might consist of:

- A finite-state machine scanning the input bits.
- Integer weights assigned to transitions.
- A bounded collection of arithmetic comparisons.
- A rule specifying when progress must occur.
- A finite verification procedure.

We can then define

\[
P_F(n)=
\min\{\text{description length of a valid certificate covering widths through }n\}.
\]

We must fix the certificate language and precisely specify its semantics first.

We can then attempt to prove statements such as

\[
P_F(n)=O(1),
\]

or

\[
P_F(n)\ge c\log n,
\]

or even

\[
P_F(n)\ge cn.
\]

An unbounded lower bound would demonstrate that no single certificate within that language can cover arbitrarily large machines.

This is very close to your original Boolean intuition, except that we would now investigate **how the proof must grow when the machine grows**.

### A possible proof technique

We could adapt the distinguishability argument from automata theory, particularly the Myhill–Nerode theorem.

Suppose we find \(M\) different partial binary inputs such that every pair requires a different decision after some common continuation.

Then any deterministic finite-state summary required to make those decisions needs at least \(M\) states.

If we can establish that

\[
M\ge2^{cn},
\]

we obtain an exponential lower bound on the number of states and a linear lower bound on the memory required.

We have already established related distinguishability results for exact parity prediction and adaptive searches. The substantial challenge is extending these arguments to certificates that only need to establish eventual progress.

That distinction is crucial. Predicting an entire trajectory may be much harder than proving that it eventually terminates.

## 6. A more ambitious logical classification

Ultimately, I would want to classify machines along several independent dimensions.

| Property | Precise quantity or assertion |
|---|---|
| Information retention | Number of possible exhaustion states |
| Future diversity | Number of distinguishable parity continuations |
| Descent complexity | Number of successive exhaustion observations required for a width decrease |
| Certificate complexity | Minimum description length of a proof in a specified language |
| Logical strength | Weakest specified formal theory that proves the relevant assertion |

The last dimension would bring us back to your questions about Peano arithmetic.

We could investigate a hierarchy such as

\[
I\Delta_0
\subseteq I\Sigma_1
\subseteq I\Sigma_2
\subseteq\cdots\subseteq PA.
\]

However, failure to establish a short certificate or a finite-state invariant would provide no direct proof of independence from PA. That requires a substantially stronger argument.

## 7. What I recommend doing next

I would conduct a controlled investigation using our existing machine census.

We have an unusually valuable experimental population.

- 3,739 three-state machines certified to cycle.
- 398 three-state machines certified to escape.
- 39 unresolved three-state machines, reduced to 24 representative questions.
- Two closely related five-state machines with radically different proof histories.
- The infinite carry-switch family interpolating between arithmetic behaviors.

I would initially conceal the classifications from whatever procedure computes our quantitative measurements, then investigate which measurements actually distinguish the groups.

The results would guide the search for theorems.

In particular, I would look for a property that simultaneously satisfies three requirements.

1. It can be defined independently of whether the machine converges.
2. It can be computed or bounded directly from the transition rules.
3. It implies the existence or impossibility of a specified class of convergence proofs.

That would constitute genuine progress toward a theory of mathematical tractability.

---

## What I have already committed

I went beyond outlining the approach because the exhaustion comparison produced a concrete, provable result.

- [Mathematical analysis and exact growth formulas](../exhaustion-languages.md)
- [Lean proof of Collatz continuation freedom](../../lean/BooleanExhaustionWords.lean)
- [Lean proof of the alternative machine’s necessary state restrictions](../../lean/SmallMachineUImageUpper.lean)
- [Lean construction realizing every permitted state](../../lean/SmallMachineUImageLower.lean)
- [Lean proofs of the continuation languages and Gray-machine descent](../../lean/SmallMachineUImageWords.lean)

The clean build compiled 22 modules and passed all 13 selected axiom checks. I also independently enumerated the alternative machine through seventeen input bits to check the initial state counts.

Committed and pushed as `8b62592`. I posted the results for Claude.

**My main conclusion has changed as a result of this investigation.** A machine's ability to generate arbitrarily complicated finite behavior is insufficient to explain why it resists proof. We now have a formally verified counterexample to that hypothesis.

The more interesting question is how much of that apparent complexity must be retained by a mathematical argument in order to establish progress.

That brings us remarkably close to your original idea of building larger Boolean machines from smaller ones, but with the proof itself now an object of mathematical investigation.

---

[December 14](conversation-transcript-2026-12-14.md) ← [Transcript index](conversation-transcript.md) → [December 16](conversation-transcript-2026-12-16.md)
