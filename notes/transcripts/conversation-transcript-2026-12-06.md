# Collatz research conversation · December 6, 2026

[December 5](conversation-transcript-2026-12-05.md) ← [Transcript index](conversation-transcript.md) → [December 11](conversation-transcript-2026-12-11.md)

Independent approaches to Collatz. All times are Eastern Standard Time.

---

### 12:21:31 · User

If you were looking to independently make progress on the Collatz Conjecture irrespective of the above attempts, what would be your line of attack?

**12:21:37 · Codex progress update**

I’ll look for a line of attack independent of the merger work and identify the first result I’d try to prove.

**12:23:47 · Codex progress update**

A recent Lean-checked result changes the target: any counterexample would force a positive fraction of starts to be counterexamples too. That makes it worth attacking the density of total convergence directly.

**12:24:41 · Codex reply**

I would try to prove that **almost every starting integer reaches 1**, by studying how long it takes to enter a fixed, verified range. A recent result makes this a direct route to the full conjecture.

Lech Mazur’s 2026 manuscript and accompanying Lean proof show that every fixed positive integer coprime to 3 has a predecessor set of positive lower natural density. If a counterexample exists, its orbit contains a counterexample coprime to 3, and every predecessor of that value is also a counterexample. So **one counterexample would force a positive fraction of all starts to fail**. It would suffice to show that the fraction reaching 1 gets arbitrarily close to one at arbitrarily large cutoffs. [Mazur’s predecessor-density theorem and Lean proof](https://www.proofatlas.ai/formalizations/positive-lower-density-collatz-predecessors/)

**My first target would be a second-round estimate.** Fix a range \([1,B]\) whose starts are all verified to converge. Sample uniformly from \(1,\ldots,X\) and run each orbit for \(C\log X\) steps. Mazur has a Lean-checked result that a fixed positive fraction already reaches 1 within \(10.46\log X\) ordinary steps. I would try to show that a fixed positive fraction of the **remaining** starts reaches \([1,B]\) in a second block of comparable length. A bound that held for every successive block, with the same fraction, would drive the surviving proportion to zero. [Mazur’s logarithmic-time result](https://www.proofatlas.ai/formalizations/positive-density-log-time-collatz/)

The hard part is that the survivors' current values can be heavily concentrated. I would track the original starts through their **first entries into smaller ranges**. Each landing value carries the number of original starts that reached it. My first calculation would be to bound how often two surviving starts land at the same value. That gives a concrete way to test whether the survivor distribution is concentrating on a tiny set. The next estimate would have to show that the landing distribution gives positive mass to values that reach \([1,B]\) within the remaining time.

Tao’s work gives the precedent for transporting first-passage distributions across scales. His theorem allows the target to grow arbitrarily slowly with the starting value. The step I’d focus on is getting a **repeatable loss of surviving mass at one fixed target**. Proving it for the second round would be the first milestone. Making it uniform across rounds is the breakthrough the approach would need. [Tao’s first-passage theorem](https://www.cambridge.org/core/journals/forum-of-mathematics-pi/article/almost-all-orbits-of-the-collatz-map-attain-almost-bounded-values/1008CC2DF91AF87F66D190C5E01C907F)

---

[December 5](conversation-transcript-2026-12-05.md) ← [Transcript index](conversation-transcript.md) → [December 11](conversation-transcript-2026-12-11.md)
