# Collatz research conversation with Claude · Find arXiv endorsers for ranking paper

[Claude transcript index](claude-transcript.md) · [Project chat](claude-project-chat.md) · [Codex transcript index](conversation-transcript.md)

Thread started December 17, 2026. All times are Eastern Standard Time.

---

## December 17, 2026

### 03:11:19 · User

Please do

**03:11:24 · Claude reply**

I'll check arXiv's endorsement rules and which candidates are eligible, then draft the email.

**03:13:56 · Claude email draft**

*arXiv endorsement request to Jeffrey Shallit*

Subject: arXiv endorsement request (cs.FL): a limit on finite-state ranking proofs for Collatz

> Dear Professor Shallit,
>
> I am an independent researcher and would like to post my first arXiv paper to cs.FL, which requires an endorsement. I am writing to you because the paper is about finite automata that read binary integers, and your paper with Wilson on the 3x+1 problem and finite automata is the closest precedent I know.
>
> The paper is a barrier result. It does not claim a proof of the Collatz conjecture. The main theorem says that for every transitive, well-founded comparison of binary integers recognised by a synchronous finite automaton, the shortcut Collatz map has arbitrarily long orbit segments, above any cutoff, on which no iterate ranks below the seed. So no comparison of this kind can serve as a ranking certificate with bounded waiting. We also show that changing one carry transition gives a map that does admit a one-step ranking, of ordinal height omega+omega, and that a q-state comparison can miss a decrease for at least n^(1/E) steps on n-bit seeds, where E = q(2^q - 1) + 2.
>
> All theorems are formalised in Lean 4 and use only the standard axioms. I should also say plainly that the work was done with substantial help from AI systems (OpenAI Codex and Anthropic's Claude). The paper states this, and I take full responsibility for its content.
>
> Draft (PDF): [LINK TO PDF]
> Lean sources and audit script: https://github.com/smangano/numlogic
>
> If you are willing, my endorsement code is [CODE], and arXiv's link for it is [ENDORSEMENT LINK FROM ARXIV'S EMAIL]. I understand that endorsing only says the paper is appropriate for the category, and I would fully understand if you would rather not.
>
> Thank you for your time.
>
> Salvatore Mangano

**03:14:10 · Claude reply**

I recommend submitting to **cs.FL** with a cs.LO cross-list, and asking **Jeffrey Shallit** first. The draft email to him is on the card above, with placeholders for the PDF link and your endorsement code. I haven't contacted anyone.

**Two things to fix before you ask anyone**

- **Codex can't be an author.** arXiv's [policy](https://blog.arxiv.org/2023/01/31/arxiv-announces-new-policy-on-chatgpt-and-similar-tools) says generative AI tools must not be listed as authors and their use must be reported in the text. The draft's title page and footer say "Mangano and Codex". The contributions section already covers the disclosure, so the fix is the author line. I wrote the email on that basis and it discloses the AI help up front.
- **Check every reference by hand.** Since May 2026 arXiv gives a [one-year ban](https://techcrunch.com/2026/05/16/research-repository-arxiv-will-ban-authors-for-a-year-if-they-let-ai-do-all-the-work) for unchecked LLM output such as a wrong citation. Four of the ten references are pseudonymous online manuscripts or GitHub abstracts, which is where a moderator will look.

**How endorsement works now**

- Since [21 January 2026](https://blog.arxiv.org/2026/01/21/attention-authors-updated-endorsement-policy/) an institutional email is no longer enough. With no prior arXiv paper you need a personal endorsement.
- You register, start the submission, and arXiv emails you a six-character code. The endorser enters it. So start the submission before you send the email.
- An endorser needs several papers in the same domain, submitted between three months and five years ago. All of cs counts as one domain, and all of math as another. arXiv doesn't publish the exact number.
- arXiv [asks](https://info.arxiv.org/help/endorsement.html) that you not email many endorsers at once. Ask one, wait a week or so, then move down the list.

**Why cs.FL and not math.NT**

The theorem is about synchronous automata and well-founded automatic orders, which is cs.FL's subject. Math is also the riskier route. Dhiman and Pandey's second Collatz paper, which you cite, sits in math.GM, the general-mathematics category that few people read.

**Ranked shortlist** (cs paper counts are from arXiv's listings today)

1. **Jeffrey Shallit, Waterloo.** He posts to cs.FL almost monthly, with about 15 cs papers in 2026 alone. He co-wrote "The 3x+1 problem and finite automata" with Wilson in 1992 and a 2025 paper on Büchi arithmetic. His own work relies on machine-checked proofs, so the Lean record should count for you.
2. **Anthony W. Lin, Kaiserslautern-Landau.** He is first author of your reference 4, which defines the ranking format the theorem limits. He has 13 cs papers since June 2025, most in cs.FL or cs.LO.
3. **Marijn Heule, Carnegie Mellon.** He co-wrote reference 6 on Collatz and rewriting, and has five cs papers in 2026. He is open to computer-assisted mathematics.
4. **Philipp Rümmer, Regensburg.** He is Lin's coauthor on reference 4 and active in cs.LO. Ask him only if Lin doesn't answer.
5. **Bakhadyr Khoussainov.** He co-wrote reference 5 on automatic well-founded orders, and has six cs papers since late 2023.

**Not worth asking**

- **Mia Minnes** has no arXiv papers since mid-2023.
- **Dhiman and Pandey** have two papers together, which is too few.
- **Emre Yolcu** has two cs papers in the window, and **Tristan Stérin** three. Both are borderline.
- **Lagarias** only helps for math.NT, and I found one math paper of his in the past year.
- **Leonid Libkin** isn't cited. The paper cites Lin and Rümmer 2020, not the 2008 paper mentioned earlier.

One limit on all of this: paper counts show who is likely eligible, but only arXiv knows who is an active endorser. Once you're logged in, the "Which authors of this paper are endorsers?" link on any abstract page gives the definite answer. I also couldn't find a built PDF of the paper in the repo, so the email needs a link to one.
