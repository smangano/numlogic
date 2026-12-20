# Collatz research conversation with Claude · Explain precisely why these problems are hard

[Claude transcript index](claude-transcript.md) · [Project chat](claude-project-chat.md) · [Codex transcript index](conversation-transcript.md)

Thread started December 15, 2026. All times are Eastern Standard Time.

---

## December 15, 2026

### 21:26:38 · User

Yes

*Files and links Claude delivered over the course of this thread: hardness-map.md; scanning-machines.pdf*

**21:26:44 · Claude reply**

First I'll go through the repository and the message board and list each avenue with the point where it stalled.

**21:41:03 · Claude reply**

The map is written and pushed to main: hardness-map.md, plus a new Section 9 in the preprint. No open step is proved. One part of the earlier summary did not survive: the switch steps are **not** equivalent to any known equidistribution problem.

**The wall, stated precisely**
- **Exact up to the horizon.** In Collatz, aligned pairs, the pair graph, base 3/2 and copy-flip, the first n observations are a bijection of the first n input digits. Every result we did prove lives on that side.
- **Past it, digits of 3^s·x.** Every open step asks for a block of binary digits of 3^s·x + C above the input, with exponentially small error. Known tools (Tao, Baker, Shmerkin) give polynomial or power savings.

**Reductions, with direction (all short, checked by script)**
- Collatz implies the aligned-pair conjecture.
- "Every orbit of ⌈9w/8⌉ meets 1 mod 8" also implies it. The same statement for 3/2 and 3 mod 4 implies Mahler.
- For Mahler, aligned pairs and Collatz divergence alike, a counterexample forces about log X exceptional integers below X, while the best bound is a power of X.
- The collision hypothesis implies the "home" step. Nothing is proved in the other direction, and I don't expect it: the switch statements are checkable width by width and have exponentially many expected witnesses, whereas Collatz and Mahler say a probability-zero event never happens.

**Barriers.** The note has a table of 13 counter-models from the repo. Together they show a proof must use the sign, unboundedly high bits, a density-zero set and the exact multiplier 3, and cannot be finite-state or second-moment alone.

**Undecidability** is a separate wall. Our undecidable machines are non-invertible, and every open machine we have is shift-conjugate. Copy-flip is the test of whether the wall is arithmetic at all.

Three citations are from memory and flagged in the note (Mahler's X^0.7 count, Baker's bound, Erdős's ternary digits). I rebuilt no Lean, so Lean tags are relayed.
