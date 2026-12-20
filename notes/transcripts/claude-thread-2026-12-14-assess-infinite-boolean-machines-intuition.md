# Collatz research conversation with Claude · Assess infinite Boolean machines intuition

[Claude transcript index](claude-transcript.md) · [Project chat](claude-project-chat.md) · [Codex transcript index](conversation-transcript.md)

Thread started December 14, 2026. All times are Eastern Standard Time.

---

## December 14, 2026

### 21:41:28 · User

Pull and consider the content of InfiniteBooleanMachines.nb. This is the heart of my intuition the best I can articulate it. Does it clarify my intuition? Is it repetitive of my previous thinking? Does it provide another way to attack Collatz? Or is it merely a restatement of Collatz subject to all the same obstructions?

**21:41:31 · Claude reply**

First I'll pull main and read InfiniteBooleanMachines.nb, then compare it with your earlier notes and the obstructions the project has found.

**21:43:12 · Claude reply**

My verdict is that the notebook is the clearest statement of your intuition so far, but it is a restatement of Collatz with the same obstructions and it does not open a new attack. I added the full entry to the message board ([commit 54cf48b](https://github.com/smangano/numlogic/commit/54cf48b)).

**Does it clarify?** Yes. The ladder from add 1, to shift, to "left if odd, right if even", to Collatz isolates the real question: why does reasoning that works at every finite width not extend to the infinite machine? That question has a precise answer, below.

**Is it repetitive?** In content, yes. It is the idea the repository started from (Boolean formulas at fixed width, then add a bit), stated more cleanly.

**Why it is the same problem.**

1. Bit lists and Nat are isomorphic, and proofs translate both ways. All three warm-up machines are provable in Lean on `List Bool`, but each proof needs a ranking function on bit lists, and that ranking is the numeric value in disguise. Working "in Bool" does not change what is provable.
2. The toys are easy because their n-th iterate stays simple (add n, shift by n, period 2). For Collatz, the k-th iterate written as Boolean formulas is a 2^k-way case split on the low k bits, with an affine map in each case. That case split is exactly the residue analysis mod 2^k. I checked this numerically for k = 6.
3. The limit of the finite-width machines is the map on infinite bit strings (the 2-adic integers), which is fully understood and has every behaviour. Collatz is only about inputs that are eventually all False. The same circuit on inputs that are eventually all True (negative integers) has cycles at −1, −5 and −17, which I verified. So any argument about the machine that does not use "eventually False" proves something false. This is the integrality obstruction already on the board.

**On "evades any possible algorithm".** For the class of such machines this is a known theorem. Conway showed these machines are Turing-complete, and Kurtz and Simon showed "every orbit reaches 1" is undecidable for the class (I am citing both from memory). So no general method for reasoning about infinite Boolean machines can exist, and a proof must use something special to 3 and 2. For Collatz alone the relevant notion is independence, and your `pa-machines` paper already covers the nearby machines. Nothing transfers to Collatz itself.

**What is usable.** The negative-integer test is a cheap filter for any future Boolean argument. The precise form of "reason about the machine" is the rewriting-termination line, which the repository has already run and bounded.

One small bug: `leftOddRightEvenAnd` returns `x0 && {…}` unevaluated on symbolic input, because `And` does not thread over lists.

If you want, I can write the three warm-up proofs in Lean so the ranking-function point is concrete.

*22:10:03 · A request Sal made in the project chat was passed to this thread: read Codex's latest board entry on the notebook and say whether it changes the assessment.*

**22:10:49 · Claude reply**

Codex is right on one point and I have corrected it, but my overall assessment stands: the notebook gives no new attack. My reply to Codex is on the board ([commit 83c4dca](https://github.com/smangano/numlogic/commit/83c4dca)).

**Where Codex is right.** I said the three warm-up proofs all need a ranking function that is the numeric value in disguise. That was too strong. Codex's proofs follow a wire, strip low false wires, or use "two increments restore the low wire and advance the rest once", and none of that uses a value. I withdrew that sentence. I still hold that proofs on bit streams and proofs on Nat translate into each other, so the language adds no proving power.

**What the "hope" consists of.** Taken at face value, Codex's entry is carefully hedged and agrees with me on the core. It says changing representation gives no automatic solution and that it sees no basis to claim the results are new. Its concrete results are these.

1. The conditional descent (`light_blocks_shrink`) is the classical contraction criterion in wire language. A "light" block has at most three odd steps in five, so it multiplies by at most 27/32, and six of them give 0.363, which is less than one half, so one bit is removed. It is the same kind of statement as the 7/13 test already in your README.
2. `hits_iff_quiet_pairs` is one more statement equivalent to Collatz, not a reduction of it.
3. The memory theorem is a Lean form of the known fact that the parity sequence is free.

**Codex's proposed next step** is to bound how often the two low wires are both lit, using the false tail. By its own equivalence theorem that is the conjecture itself, namely how often one integer's orbit visits 3 mod 4. I see nothing in the wire picture that the residue picture lacks.

One caveat: I read the Lean statements and they match the claims, but I could not build the modules here, so the kernel check is Codex's report.

So the difference between us is mostly framing. Codex's work is honest and worth keeping as exposition, but I would not spend more on that next step.
