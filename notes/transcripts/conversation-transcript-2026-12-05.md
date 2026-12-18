# Collatz research conversation · December 5, 2026

[December 4](conversation-transcript.md#december-4-2026) ← [Transcript index](conversation-transcript.md) → [December 6](conversation-transcript-2026-12-06.md)

General Boolean machines and divergence. All times are Eastern Standard Time.

---

### 02:48:31 · User

If we consider more broadly Boolean machines that have a rule that transforms the N bit machine to an N+1 bit machine, is there a classification rule that states the machine will produce larger and larger bit sequences for some inputs were larger is the sense of interpreting the bits as a encoding an integer base 2.

**02:48:34 · Codex progress update**

I’ll separate what the width-extension rule alone can tell us from what becomes decidable when the machine has a more specific structure.

**02:49:51 · Codex progress update**

The width-extension rule alone admits a counterexample. A circuit family can preserve every low output bit as it grows, yet deciding whether one input escapes can still encode the halting problem.

**02:50:17 · Codex reply**

**A rule for extending the machine by one bit does not, by itself, give a way to decide whether some input grows without bound.** This holds even when each extension appends one output bit and preserves all the earlier outputs. With additional structure, there are exact classification rules.

I’m interpreting the machine as a function \(F\) on nonnegative integers, with its output fed back as the next input. An unbounded orbit of such a deterministic machine tends to infinity. If it ever repeated a value, it would enter a finite cycle.

### Why the width rule alone is insufficient

Take any program \(P\). Build a Boolean machine that looks for the first zero bit of its input, counting from the least significant end. If that bit is at position \(i\), set it to one exactly when \(P\) has yet to halt after \(i\) steps. Leave every other bit alone.

This has a simple width extension. To append output bit \(i\), check whether all lower input bits are one and advance the simulation of \(P\) by one step. The earlier output bits remain valid for either value of the new input bit. This low-bit compatibility is the defining property of a [T-function](https://arxiv.org/abs/cs/0612038).

- If \(P\) runs forever, the seed \(1\) gives \(1,3,7,15,31,\ldots\), strictly increasing at every step.
- If \(P\) halts after \(H\) steps, only the lowest \(H\) bits can ever change. Every input eventually becomes fixed.

A classifier for this family would decide the halting problem. In fact, **every fixed-width truncation eventually becomes fixed in both cases**. What can grow without bound is the number of steps it takes to get there.

### What can be classified

For a low-bit-compatible machine, follow a given seed modulo \(2^N\) until its first repeated state. Count the distinct residues visited. **The integer orbit is bounded exactly when these counts stay bounded as \(N\) increases.** Any finite collection of distinct integers can be distinguished once you keep enough low bits. This gives your width induction a precise target. The bound must hold uniformly across widths for the seed in question.

There is also a class with an actual decision procedure. Suppose \(F\) is **order-preserving** and a finite automaton recognizes its input-output pairs in binary. Then some orbit escapes exactly when the set of integers \(b\) with \(F(b)\le b\) is finite. Each such \(b\) bounds every orbit started at or below it. If there are only finitely many, start above them and every step strictly increases. Binary comparison gives a finite automaton for that set, and a graph check decides whether it accepts finitely many canonical binary numerals. [Automatic structures and finite-state definability](https://arxiv.org/pdf/cs/0703064)

For **Collatz**, your width intuition exposes a specific issue. At every finite length \(N\), the positive input \(2^N-1\) realizes \(N\) consecutive increasing steps. These input prefixes fit together perfectly as \(N\) grows. Yet the resulting infinite string of ones represents \(-1\) in the 2-adic integers, and no positive integer realizes it. So a Collatz argument based on width extension needs a way to connect a surviving infinite branch to the bits of **one fixed positive input**. The extension rules tell us how the branches fit together. That extra constraint tells us which branches can describe an actual integer orbit.

### 03:01:13 · User

If one observes that the machine family does not diverge on any input for machines on N bits to N+k bits can one say anything about a machine in that family of N+k+1 bits

**03:01:44 · Codex reply**

Let \(W=N+k\). Even if you have **proved** that every starting input below \(2^W\) has a bounded orbit, the very first \((W+1)\)-bit input, \(2^W\), can still escape.

Here’s a Boolean machine that does exactly that. **Leave the lowest \(W\) bits alone and shift the entire block above them one place to the left.** Every input below \(2^W\) is fixed because its upper block is zero. But the first input with a nonzero upper block gives
\[
2^W\;\longrightarrow\;2^{W+1}\;\longrightarrow\;2^{W+2}\;\longrightarrow\;\cdots.
\]
The extension rule uses only wiring, and each new width preserves all the lower output bits. So this failure can occur even with a very simple extension rule.

You **can** say something about the next width when the family preserves low bits. The orbit modulo \(2^{W+1}\) must project onto the known orbit modulo \(2^W\). Each old state has only two possible lifts, so the new projected orbit can visit at most twice as many distinct states. That controls one extension. To rule out escape, you need a bound that holds across *all* later extensions for a given seed.

For **Collatz**, the concrete induction step is this. If every positive input below \(2^W\) is already known to converge, prove that every new input \(2^W\le n<2^{W+1}\) eventually drops below \(2^W\). It may climb to much greater widths along the way. The missing ingredient is a rule that guarantees the **return** for the whole new band.

### 10:25:25 · User

It automatically adds the output as an image cell but the cell does not have a remove option like other cells.

**10:25:37 · Codex progress update**

I’ll check whether this project contains the notebook editor that creates the image cell.

**10:25:46 · Codex reply**

Is this in **Leibniz** or **Mathematica**? This project contains the notebooks, and the fix depends on which editor is creating the image cell.

If it’s Mathematica, click the image cell’s own bracket on the right and press **Delete** to remove just that output. [Wolfram documentation](https://reference.wolfram.com/language/workflow/MakeANotebookFileSmaller.html)

### 10:26:18 · User

sorry wrong chat. ignore

**10:26:20 · Codex reply**

Got it.

---

[December 4](conversation-transcript.md#december-4-2026) ← [Transcript index](conversation-transcript.md) → [December 6](conversation-transcript-2026-12-06.md)
