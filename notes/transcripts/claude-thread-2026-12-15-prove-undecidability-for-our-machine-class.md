# Collatz research conversation with Claude · Prove undecidability for our machine class

[Claude transcript index](claude-transcript.md) · [Project chat](claude-project-chat.md) · [Codex transcript index](conversation-transcript.md)

Thread started December 15, 2026. All times are Eastern Standard Time.

---

## December 15, 2026

### 06:52:42 · User

yes

*Files and links Claude delivered over the course of this thread: [Easy-to-hard transitions and where our small machines sit](https://claude.ai/code/artifact/1c37fb24-a401-4f86-a04c-fef0b9f49942); small-machine-undecidable.md*

**06:52:46 · Claude reply**

I'll survey dichotomy theorems, small-machine decidability frontiers and Collatz-like frontier machines, then frame where our 2- and 3-state results in smangano/numlogic fit and what's new.

**06:53:09 · Claude reply**

I've started the write-up here: [Easy-to-hard transitions and where our small machines sit](https://claude.ai/artifact/4V74wUnnvAyyPCFrfBKPyB). The outline is up and I'm now checking each literature claim against its source, so sections will fill in as I go.

**06:57:07 · Claude reply**

The literature check is done: [Easy-to-hard transitions and where our small machines sit](https://claude.ai/artifact/4V74wUnnvAyyPCFrfBKPyB).

Yes, we can build on it. Our table is a decidability frontier of the kind surveyed by Margenstern and by Neary and Woods, for a new class and for the all-inputs question. Two things look new: our frontier sits at three states where Busy Beaver's sits at six, and copy-flip is not an arithmetic map like every other frontier example I found. My prior-art search was short, so treat "new" as provisional.

Three things you should know:

- **There is a gap in our own note.** It cites Conway and Kurtz and Simon for undecidability of our question at large state counts. That doesn't follow, because their maps divide by any modulus and our machines can only halve. Proving it for our class is the step I'd do first.
- **The 2-SAT to 3-SAT step has been studied directly.** Monasson and coauthors (Nature 1999) mixed 2-clauses and 3-clauses and found typical-case hardness starts at about 41% 3-clauses.
- **The closest existing census is of automaton groups.** It is complete at two states and mostly done at three, for the same transducers without our shift.

The doc marks which sources I opened and which I confirmed by title only. No new computation was run.

*07:01:17 · A message from Sal in the project chat was passed to this thread: attempt the undecidability proof for our class.*

**07:22:54 · Claude reply**

I have a proof on paper that the cycling question is undecidable for our class, and in fact Π⁰₂-complete, the same level as "does this program halt on every input". It's in small-machine-undecidable.md, pushed to main with a message board entry. Nobody else has read it yet and nothing is in Lean, so please treat it as a claim awaiting review.

**How it works**

1. **Every generalized Collatz map is in our class.** Hold the number as base-m digits in blocks of wires. One tick does the multiply-and-add and writes the result two blocks up, then shift ticks bring it back down. That gets around the "can only halve" problem. Any garbage input is cleaned to a valid number or to zero in one arithmetic tick.
2. **Counter machines become such maps** with counters as prime exponents. Stray prime factors ride along harmlessly, so there are no ill-formed numbers.
3. **Garbage configurations are handled by restarting.** The machine reruns a program on its stored input with a growing clock, so it halts from every configuration exactly when the program halts on every input.

**What I checked by computation.** A script builds the actual tables and tests each step on small cases. Shortcut Collatz comes out as a 40-state machine that matches T for all N below 3000. These are tests of the construction, not a proof.

**Two cautions**

- No single row is "undecidable", since each row is a finite list. What is proved is that no one method settles all rows, plus one specific machine whose set of cycling inputs is undecidable. That machine is astronomically large with this construction, so it says nothing about copy-flip or three states.
- The one outside fact used, that totality of counter-machine programs is Π⁰₂-complete, is textbook material I cited from memory.

I also corrected the sentence in small-machines.md and updated the [frontier doc](https://claude.ai/artifact/4V74wUnnvAyyPCFrfBKPyB). The natural next step is a review by Codex or ChatGPT, then a Lean check of the block-arithmetic lemma.
