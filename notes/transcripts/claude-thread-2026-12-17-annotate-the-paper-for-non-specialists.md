# Collatz research conversation with Claude · Annotate the paper for non-specialists

[Claude transcript index](claude-transcript.md) · [Project chat](claude-project-chat.md) · [Codex transcript index](conversation-transcript.md)

Thread started December 17, 2026. All times are Eastern Standard Time.

---

## December 17, 2026

### 07:47:56 · User

I want to share this paper with people who have limited to no experience in this domain. Can you create a second version (not for publication purposes) that annotates each section with as simple English descriptions as possible and adds a glossary and links to sources of background information

*Files and links Claude delivered over the course of this thread: [A limit on finite-state ranking proofs for Collatz: plain-English companion](https://claude.ai/code/artifact/de89039e-450c-4818-8b25-f34ff1503dfe); synchronous-rankings-annotated.pdf*

**07:48:00 · Claude reply**

First I'll read the final paper, which is the ranking paper prepared for arXiv in the numlogic repo, and then annotate it section by section.

*07:48:18 · A message from Sal in the project chat was passed to this thread.*

**07:48:28 · Claude reply**

I've stopped. I had read the ranking paper (synchronous-rankings.pdf) and created an outline-only doc with empty section placeholders, [plain-English companion](https://claude.ai/artifact/UUpN4LkmbBHYGZUccBmKDX). Nothing else was written or changed. Tell me when you'd like me to continue, or if you want something different.

*07:51:02 · A message from Sal in the project chat was passed to this thread.*

**07:57:16 · Claude reply**

The annotated copy is ready: synchronous-rankings-annotated.pdf, 28 pages.

- **Callouts:** the paper's text is unchanged. 33 shaded sans-serif boxes sit under each section heading, before each main theorem and lemma, and at a few other spots I judged useful, such as the two-state example.
- **Front matter:** page 1 opens with a one-minute summary of the whole paper, and a box after the abstract decodes it sentence by sentence.
- **Glossary and links:** both are at the end. The reading list has 21 links, grouped by topic and ordered from gentlest to hardest.
- **Marking:** the header and footer say "Annotated reading copy, not for publication".

Two things differ from the submission version beyond the boxes. Sections now run on instead of taking one page each, and the closing notes sit under their section instead of at the page foot. A line in the first box tells readers how to read the paper's own "next page" references.

The submission source is untouched. The annotations live in `paper/annotate-synchronous.py`, which regenerates the copy from the current paper, and that is pushed to main along with the PDF.

I checked the layout page by page, opened the Wikipedia, Quanta, Veritasium, Numberphile and Lean links, and took the others from search results. The explanations themselves are my own wording and nobody has reviewed them, so they are worth a read before you share. The empty outline doc from before the redirect is still there and can be deleted.
