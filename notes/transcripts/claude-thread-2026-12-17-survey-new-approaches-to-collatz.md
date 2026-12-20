# Collatz research conversation with Claude · Survey new approaches to Collatz

[Claude transcript index](claude-transcript.md) · [Project chat](claude-project-chat.md) · [Codex transcript index](conversation-transcript.md)

Thread started December 17, 2026. All times are Eastern Standard Time.

---

## December 17, 2026

### 02:59:58 · User

Do the survey

*Files and links Claude delivered over the course of this thread: [Collatz: survey of new approaches, 2025–26](https://claude.ai/code/artifact/ed270f22-d94a-4590-b568-f2ec7ec78050)*

**03:00:01 · Claude reply**

I'll search 2025–26 papers and preprints for Collatz approaches that go beyond the known barriers, and judge each one skeptically.

**03:04:13 · Claude reply**

The survey is done, and the answer is still no: nothing from 2025–26 gives a path to settling Collatz. The full write-up is in [Collatz: survey of new approaches, 2025–26](https://claude.ai/artifact/WHWS1oLuyWTKqpC5vLJZiF).

Three things did change, and the earlier summary in the project chat missed the first.

- **Positive density is now claimed.** Mazur (September 2026) reports that a fixed positive fraction of all integers reaches 1, replacing the x^0.84 bound from 2003. It is AI-produced, Lean-checked, and Codex rebuilt it in our repo, but no human specialist has refereed it and its constants are towers of exponents.
- **That moves the wall rather than removing it.** With the companion predecessor theorem, "density one" becomes equivalent to the full conjecture, so the step from positive density to density one is the whole problem.
- **Barrier results are getting crowded.** Sharpe, Nashida and Chang each posted no-go theorems in 2026 that sit near our ranking barrier. I'd finish that paper soon and add a related-work section separating it from theirs.

The one claimed resolution that was machine-checked (Kumar's Lean "disproof", July 2026) turned out to be a Lean kernel bug.

A caveat on method: I read abstracts and READMEs through a summarizing reader, and did not read any proof line by line.
