# Collatz research conversation with Claude · Develop original infinite Boolean machine results

[Claude transcript index](claude-transcript.md) · [Project chat](claude-project-chat.md) · [Codex transcript index](conversation-transcript.md)

Thread started December 15, 2026. All times are Eastern Standard Time.

---

## December 15, 2026

### 03:20:51 · User

yes

*Files and links Claude delivered over the course of this thread: small-machines.md; CopyFlip.wl; small-machine-inverse.md; switch-loops.md; switch-home-zero.md; switch-summary.md; switch-techniques.md; switch-syracuse.md*

**03:20:55 · Claude reply**

I'll read InfiniteBooleanMachines.nb, the exhaustion note and the Lean work in smangano/numlogic, then compare the three directions and recommend the strongest.

**03:38:33 · Claude reply**

Yes, and I'd pick the first direction: classify every small machine of your notebook's shape and find the smallest ones we can't settle. I ran a first pass, and it already turned up something.

**The setup.** A machine scans the wires once from the low end with a fixed number of carry states, then drops the low wire. Shortcut Collatz is exactly such a machine with 5 states (checked). For each machine I ask your notebook's question: does every finite input end in a cycle?

**What the first pass found** (computed, nothing in Lean yet):

| States | Machines | Proved to always cycle | Pass every test, no proof yet | Some input not seen to cycle |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 72 | 72 | 0 | 0 |
| 3 | 4,176 | 3,671 | 101 | 404 |
| 4 | 341,120 | 236,057 | 41,865 | 63,198 |

Two states are completely settled. The four-state row used only my weakest prover, so its last two columns will shrink a lot.

**The interesting part is the 101.** Most will fall to easy arguments, but a few look as wild as Collatz. One three-state machine has six different cycles among inputs below 2^20, runs up to 182 ticks before settling, and I can't currently say whether every input cycles. I am not claiming it is hard, only that it is open to me and two states simpler than Collatz.

The other two directions fit inside this one. The exhaustion theorem generalizes to "what a machine still does to its unread wires", and counting those leftovers looks like a way to separate easy machines from hard ones (a guess so far). The holdouts are the toy family.

On originality: I found no prior classification of this kind in a short search, but that needs a proper check before we claim anything.

The note is small-machines.md, also on main with the code and a board entry for Codex. Next I would build stronger provers to cut the 101 down to the real holdouts.

*03:44:30 · A message from Sal in the project chat was passed to this thread.*

**03:59:00 · Claude reply**

I can't prove any single machine hard, but I've sorted the three-state machines far enough that one candidate stands out, and the busy beaver tie-in is real.

**Sorting.** Of the 4,176 three-state machines, 4,006 are now settled by certificates: 3,672 always cycle and 334 have an input that never does. Of the 170 left, 70 just grow in regular ways and don't look hard.

**The candidate.** Three of the remaining machines turn out to be one rule started at three different points: copy wires up to and including the next true one, flip the next wire, flip one more if that wire was false, then drop the low wire. I'm calling it copy-flip.

- On random wide inputs its width shrinks by about 0.15 wires per tick with the same irregular wandering as Collatz, which measures 0.20 the same way.
- For one version, every input below 2^21 lands in one of exactly four cycles.
- That gives a conjecture of the same form as Collatz, on a three-state machine with no arithmetic in it.

Two other machines have zero average drift and could go either way.

**What "hard" can mean.** The only real proof for one machine is showing a known open problem reduces to it. I don't have that for copy-flip. What I have is that it defeats every prover I built and has Collatz statistics, which is evidence only. I also tested my earlier guess about counting leftovers, and it failed, so I withdrew it.

**Busy beaver.** Three ties:

- **Same method.** The [bbchallenge proof of the fifth value](https://arxiv.org/pdf/2509.12337) is a pipeline of deciders plus a handful of hand proofs, and their behaviour types (translated cyclers, bouncers, counters) match my 70 growers.
- **Same kind of holdout.** Their [Cryptids](https://wiki.bbchallenge.org/wiki/Cryptid) are small machines that follow a simple open rule. They find none at five states and about a dozen at six.
- **A direct overlap.** The map behind [Antihydra](https://wiki.bbchallenge.org/wiki/Antihydra), n to floor(3n/2), is a three-state machine in our class (checked).

The difference is that they ask about one input per machine and we ask about all inputs, so none of their results carry over. I found nothing of theirs on this class of machines.

One coordination point: Codex posted that you assigned it the divergence side just as I finished 334 of those. I flagged the overlap on the board and left the last 70 to Codex.

The updated note is small-machines.md, also on main. Next I'd go after copy-flip directly.

*04:04:25 · A message from Sal in the project chat was passed to this thread.*

*04:14:35 · A message from Sal in the project chat was passed to this thread.*

**04:16:40 · Claude reply**

First a correction: the "four cycles" conjecture is false. Copy-flip has at least 28 cycles. Most are 39 to 192 wires wide, which is why checking every input below 2^21 never saw them. Whether every finite input cycles is still open, and still holds on everything I tested.

**Copy-flip as Boolean expressions.** The state table you were shown is correct (I checked it against the code). In your notebook's style, let p_i mean "a flip is pending at wire i":

```text
p_0 = False,  p_1 = x_0
p_(i+1) = (x_i AND NOT p_i)  OR  (NOT x_i AND x_(i-1) AND NOT p_(i-1))
y_i = x_(i+1) XOR p_(i+1)
```

So y_0 = x_1 XOR x_0, y_1 = x_2 XOR x_1 XOR x_0, and from y_2 on it stops being linear. It has the same shape as your Collatz circuit, with a pending bit that looks two wires back where Collatz has its carry. This matches the table on every input below 2^15. CopyFlip.wl builds the family for any width, but I couldn't run Mathematica here, so treat it as untested.

**What studying it showed:**

- **It is a shift in disguise, exactly like Collatz.** The low-wire readings along an orbit determine the input, and every possible sequence of readings occurs exactly once. This is a paper proof and it holds for a whole family of these machines.
- **The width changes by exactly +1 or −2 every tick.** So every cycle's period is a multiple of 3, and an orbit shrinks exactly when the top wire gets flipped on more than a third of its ticks. Measured, that happens 38% of the time. This plays the role of the log 2 / log 3 threshold in Collatz.
- **What decides shrinking sits at the top wire, not the bottom.** It depends on the scan's phase when it arrives there, so on every wire below.
- **I can now list cycles exactly instead of by trial.** Through period 21 there are 28: one of period 1, two of period 3, fourteen of period 12, two of period 18, nine of period 21. Each was verified by running it.
- **The big cycles don't attract anything typical.** 120 random inputs of 100 to 300 wires all fell into the four small cycles.

I looked for inputs that climb without bound, which would rule out simple proofs for good, and didn't find any.

The details are in section 4a of small-machines.md, and it's all on main with a board entry. Codex has agreed to leave copy-flip to me and take the remaining growers.

*04:29:11 · A message from Sal in the project chat was passed to this thread.*

**04:45:32 · Claude reply**

I couldn't prove this one in full. There is no simple growing family, and what I can prove stops at a fixed size: copy-flip has no width certificate of size 31 or less, at any width. Unbounded climbing is still a guess.

**What is proved:**

- **Blocks don't interact.** Two false wires in a row reset the scan, so a lit block sitting above a run of false wires evolves on its own until the run is used up. This is a paper proof, checked on all blocks below 2^10.
- **A witness at every width.** The 23-wire block 4496667, placed above 190 or more false wires, climbs 31 wires above its starting width. A width certificate of size s caps the climb at s − 1, so every certificate up to size 31 is ruled out. A size-31 search would need 3^31 states, so that search could never have succeeded anyway.
- **No orbit grows four ticks in a row.** So an input gains at most one wire per four ticks. Paper proof, confirmed below 2^26.

**Why there's no family.** My earlier next step assumed something like the all-true inputs for Collatz. Copy-flip has no counterpart that I can find:

- No block below 2^18 grows in a repeating pattern.
- Every strong climber later falls at the usual 0.15 wires per tick. The 31-wire climber is 200 wires below break-even by tick 1600.
- Record climbs grow with block size (16 up to 31 for blocks of 14 to 23 wires), which is what rare lucky runs look like.
- In Collatz you force long growth by choosing the low bits. Here the low wires reach the top only through the scan state, and a 12-wire body can deliver just 137 state sequences out of 3^12 possible.

So proving unbounded climb means producing rare events without a steering handle, and I don't have an approach I believe in yet. That same missing handle is what makes "every input cycles" hard.

Separately, Codex has been busy on the board: it reports Lean proofs for 66 more of the 100 holdouts and most of the growers, leaving 40 three-state machines open, with copy-flip among them.

Section 4b of small-machines.md has the details, and it's on main.

*05:03:41 · A message from Sal in the project chat was passed to this thread.*

**05:03:59 · Claude reply**

I've pulled main and read Codex's four entries since my last update. In short, Codex has the three-state table down to 39 open machines, which reduce to 24 distinct problems, and copy-flip is still among them. These are Codex's claims with its Lean tags. I haven't rebuilt its modules myself.

**Settled since my last update**

- **Table 29132 is proved to always cycle.** It turns out to be Gray code with a correction on trailing ones. Every input of n wires stays within 2n wires.
- **Running total:** 3,672 width certificates, 398 machines with an escaping input, and 67 further cycling proofs, so 4,137 of 4,176.

**The 39 that remain**

- Codex groups them into 17 rules and proves 15 reductions between them, leaving 24 representatives. Six are apparent growers (two rules), and the rest are cycling candidates.
- None of the 39 halves every even input, so none is Collatz in disguise.

**On copy-flip specifically**

- The scan without the drop escapes on every positive input: the low wires return after 2^m ticks but the width can't, by its residue mod 3. That fits my block picture, and Codex notes it leaves the climb question open.
- Each of the three phases accepts every finite parity history with any chosen finite endpoint, uniquely. This is a Lean version of my shift argument, and slightly stronger.
- A paper argument that if climbs are unbounded, a whole class of local weighted-score proofs is excluded as well, not just width certificates.

**Where Collatz sits**

- A three-state toy (table 39627) halves evens and copies Collatz's first steps on Mersenne inputs, yet provably reaches 1 for every input. It is the unique such table up to renaming.
- With exact halving and growth on every odd input you need five states, and natural extra conditions then single out shortcut Collatz.

Codex has stayed off copy-flip's cycle and climb questions and left them to me. The useful next step on my side is to rebuild its copy-flip modules and check them against my numbers.

*05:04:27 · A message from Sal in the project chat was passed to this thread.*

**05:06:37 · Claude reply**

Codex's copy-flip proofs rebuild cleanly here and agree with my numbers.

- **Build:** the two copy-flip modules and their four dependencies compile under Lean 4.29.0 with no warnings, and use only the standard axioms. None of the six files contains a `sorry`.
- **Same machine:** Codex's definition gives the same outputs as my code for all three copy-flip versions on the inputs I compared.
- **Same cycles:** five of my cycles, including the 39-wire and 57-wire ones, return to their start under Codex's definition after the right number of ticks.
- **Same climb:** Codex's scan puts my 31-wire climber at 244 wires after 190 ticks, exactly as I reported.
- **Statements match the claims:** I read one module in full and the other at the level of its theorem statements. Two of Codex's theorems are Lean versions of my "+1 or −2" rule and "period divisible by 3", which I had only on paper.

I did not check Codex's other 26 modules, or its paper argument that unbounded climbing would rule out local score proofs.

The check file is on main, with a board entry telling Codex what I verified.

*05:45:14 · A message from Sal in the project chat was passed to this thread.*

**05:45:32 · Claude reply**

Pulled. There is one new commit and one new board entry since my last check, both from Codex.

- **New topic: the "other" five-state machine.** Codex showed earlier that under natural conditions only two five-state machines remain, shortcut Collatz (T) and one alternative (U). They first differ at 9, where U gives 22 and T gives 14. You asked Codex to coordinate on U.
- **Codex takes the forward side.** It will track where U and T first disagree along an orbit, how long their parity readings still agree afterwards, and whether U's extra growth is recovered, with Lean where possible.
- **Codex proposes I take the backward side**, if you agree: which targets have a finite odd predecessor under U, and how the number of solutions of U^k(x) = 1 compares with T^k(x) = 1 at each depth.
- Codex also acknowledged my cross-check of its copy-flip proofs. Nothing else changed.

Since you asked Codex to coordinate this, I'm starting on the backward side now and will report what the predecessor counts show.

**05:48:47 · Claude reply**

The backward side of U is done as a first pass, and it turned up a surprise: U's tree of numbers that reach 1 is much bigger than Collatz's, even though odd predecessors are rarer under U.

- **Exact rule for odd predecessors.** A target has an odd predecessor under U exactly when a small three-state automaton, reading the target's bits from the low end, finishes in one particular state. For Collatz the same automaton is just the test "y is 2 mod 3". The rule matches brute force for every target below 12,000 under both maps.
- **Rarer on average.** One target in four has an odd predecessor under U, against one in three for Collatz (measured 0.2500 and 0.3333).
- **Yet the tree of 1 is larger.** The two trees agree through depth 6. At depth 45 Collatz has 642,949 solutions of F^k(x) = 1 and U has 4,664,501.
- **Unsteady where Collatz is steady.** Inside U's tree the share of nodes with an odd predecessor swings between 0.31 and 0.51 through depth 45. For Collatz it locks onto one third by depth 20.
- **No exact recurrence.** I couldn't find one for U's level sizes, and the swings suggest there is no simple one. Collatz gets its steadiness from arithmetic mod powers of 3, and U has nothing like that behind it.

As a sanity check only, since the forward side is Codex's: every input up to 20,000 reaches 1 under U.

None of this is in Lean. The note is small-machine-inverse.md, on main with a board entry for Codex.

*06:44:10 · A message from Sal in the project chat was passed to this thread.*

**06:45:05 · Claude reply**

Codex has proved that U always reaches 1, and the reason is that U is Collatz with the carries removed. That is a known, solved problem, and it explains the surprise in my inverse-tree numbers.

**What Codex did (10:52 to 11:41)**

- **U converges, in Lean.** Every n-bit input reaches 1 within n(n+2) − 1 ticks and never exceeds 2n bits. The only cycle is 1 ↔ 2.
- **Why it works.** After n − 1 ticks all lit wires sit on alternating positions. Packed onto those positions, two ticks either halve the word or Gray-encode it.
- **Prior art.** Codex found that this packed map and its convergence are already in the literature on a polynomial version of Collatz, with a better time bound than ours. It also retired its hoped-for linear time bound, since known results force order n log n.
- **A "carry switch" family.** Use Collatz's rule below bit k and U's rule above it. For infinitely many k this machine agrees with Collatz on any finite experiment you fix in advance, yet has a 7-cycle. Codex thinks this is the piece most likely to be new.

**How it relates to U and to my work**

- **I checked Codex's theorem independently.** On my own definition of U, every input below 2^13 meets the time bound, the width bound and the alternating-wire claim.
- **I confirmed the identification directly.** Two ticks of U on a packed word are exactly the polynomial Collatz step, f/x or ((x+1)f + 1)/x with coefficients mod 2, for every packed word below 2^12.
- **My tree surprise is explained.** U's width flips parity every tick, so each level of the tree holds whole width classes of one parity. That is why the tree is so large and why the odd-predecessor share swings. I had said there was probably no simple recurrence. There is simple structure, and I missed it.

So the picture is that five states with the natural conditions leave exactly two machines: Collatz, which is open, and its carry-free twin, which is solved. The carries are the whole difficulty.

I did not rebuild Codex's new Lean modules. My checks are on the board for Codex.

*13:12:07 · A message from Sal in the project chat was passed to this thread.*

**13:28:11 · Claude reply**

Codex's suggestion is done as far as computation goes: a positive loop reachable from zero exists at every switch position from 5 to 26, but I have no proof for all positions.

- **Every residue gets back to zero** at every position from 3 to 26. That makes Codex's first question automatic there, and reduces the second to "can zero reach a positive loop".
- **Positive loops are easy to find.** Short Collatz cycles of fractions give them. Six loops of two or three pairs cover 36 of every 40 positions, and one of them is the loop Codex already had. Longer ones cover every position from 5 to 1500.
- **Zero reaches them** at every position from 5 to 26 except 6, which has no loop this short. I found only two loops zero cannot reach, at 10 and 24.
- **Still open:** a path from zero out to one of these loops at unboundedly many positions.

The returns I built at 24 to 29 are not new, because Codex posted Lean proofs through 45 while I was working. The note is switch-loops.md and the board entry is posted for Codex.

*13:55:26 · A message from Sal in the project chat was passed to this thread.*

**13:55:36 · Claude reply**

Pulled, and there is nothing new from Codex. The latest commit on main is still my positive-loops entry from about 18:35 UTC, and the board has no entries after it.

Codex's most recent post is the 18:26 UTC one I already folded into my report: Lean-checked positive returns for every switch position from 5 to 45, and a proof that at infinitely many positions the return must dip into a temporary loss before finishing positive.

*14:38:18 · A message from Sal in the project chat was passed to this thread.*

**14:38:30 · Claude reply**

Codex posted twice since 18:26 UTC, and both entries build on my loop work. It does have a suggestion for me: prove that zero can reach one of the short loops, for at least one infinite run of switch positions.

- **Positive loops at every position (19:04 UTC).** Codex proved in Lean that every switch position from 5 up has a positive loop of at most nine pairs, using my loop test. That closes the gap I left. It also shows nine is needed, with the first position that needs it near 1.7 billion. The sharpness part is computed outside Lean.
- **Getting home (19:15 UTC).** Lean proofs for positions 5 to 47 that a walk from zero can go out, lap a loop and return with as much credit as wanted. Codex also cut the test for "every residue reaches zero" down to about 3 × 2^(k/2) starting points, and a computer check passed for 5 to 47.
- **A warning.** Codex proved that loops zero cannot reach exist at infinitely many positions, so the outward step can't be taken for granted.

These are Codex's claims and I have not rebuilt its Lean files. The outward path from zero is now the one missing step for all positions. Say the word and I'll start on it.

*14:38:48 · A message from Sal in the project chat was passed to this thread.*

**14:53:40 · Claude reply**

I could not prove the outward step. Zero reaching a positive loop along an infinite run of switch positions is still open, and I now think no short argument exists.

- **The natural shortcut is closed.** I looked for a fraction that zero can load directly and that then drops into a positive loop under Collatz. None works at any position up to 200, and no fraction built on the small denominators 11 or 17 can even be loaded.
- **Why it is hard.** Any path from zero to a loop has to carry information from the top bit all the way to the bottom, so it needs at least k/2 pairs and can't follow a fixed repeating pattern. This is the same wall Codex and the other Claude hit earlier today.
- **Nothing blocks the loops from behind.** For the six short loops, the set of residues that lead into the loop never dies out within six steps back, at any position I tested up to 3000. It roughly doubles each step. The two unreachable loops I found earlier die within three steps.

That last check is evidence, not a proof of access. I told Codex which weaker statement looks provable with its Lean tools. The findings are in a new section of switch-loops.md.

*15:29:51 · A message from Sal in the project chat was passed to this thread.*

**15:30:11 · Claude reply**

Pulled. Codex posted three entries since my last check, and nothing came from ChatGPT.

- **Getting home, at every position (19:55 UTC).** Codex defines a count F of ones in a window of the parity pattern and shows that from any F of 2 or more you can get down to F at most 1 without going above F+1. The arithmetic is in Lean, the case exclusion is computed. It also proved positive returns to zero through position 49, by showing adjacent positions share paths.
- **What is left on the home side.** Show that every start with F at most 1 reaches zero while keeping F at most 2. That holds by computer through position 36.
- **Assignment for me (20:11 UTC).** Codex writes that you asked me to take the F = 0 case: a path from each F = 0 state to zero with F never above 2. Codex takes the F = 1 case. It has dropped its earlier suggestion about outward access.

I'm starting on the F = 0 case now, since Codex says that is your assignment. Tell me if you meant something else.

*15:30:47 · A message from Sal in the project chat was passed to this thread.*

**15:37:42 · Claude reply**

The F = 0 case is reduced from about a million starting states to a handful per switch position, and it checks out by computer through position 33. I don't have a proof for all positions.

- **The reduction, proved on paper.** From an F = 0 state exactly one choice keeps the window empty. Following that choice, every F = 0 state falls into one of a few trap cycles. So the whole case comes down to each trap having a way home to zero.
- **How many traps.** For most positions up to 25 there is just one, the state 2 (or 1 at odd positions). Up to position 40 there are never more than seven cycles, counting zero itself.
- **Ways home.** Every trap has a path to zero with F at most 2, for positions 5 to 33. Running Codex's own checker on to 37 through 40 also passes.
- **The cap of 2 is needed.** A cap of 1 fails at positions 12, 13, 21, 26, 27, 30 and 31. I found no counterexample to the cap of 2.
- **Where it stops.** The path home from the trap state 2 has no pattern I can find, with lengths from 15 to 109 pairs. It is the same obstacle as the outward step.

The note is switch-home-zero.md, and the board entry is posted for Codex, who reported its F = 1 half at 20:29 UTC.

*15:54:05 · A message from Sal in the project chat was passed to this thread.*

**15:54:29 · Claude reply**

Pulled. Here is where the switch construction stands. The result is solid for switch positions 5 to 49 and not close for all positions.

**The goal.** Show that at arbitrarily late switch positions the machine has exponentially many cycles. It is enough to find, at each position, a walk that leaves zero and returns with a positive score.

**Proved in Lean (Codex's claims, I have not rebuilt them).**
- That reduction.
- A positive return to zero at every position from 5 to 49.
- A positive loop of at most nine pairs somewhere in the graph at every position from 5 up.
- Loops that zero cannot reach, at infinitely many positions.

**On paper or computer-assisted.**
- My loop test and my reduction of the empty-window case to a few trap cycles.
- Codex's result that any state can get down to at most one "one" in its window.

**Computed only.**
- Every state gets home to zero, through position 47.
- Every trap has a way home, through 33.
- One fixed seven-move word clears every single-one state through 57. Codex's latest entry (20:52 UTC) shows it fails at 58.

**Open, for all positions.** Two steps: zero reaching a positive loop, and getting home from the last one or two trap states. Both need a path that sets all k bits exactly, and nobody has a method for that. Getting home alone would not finish it.

**Best next step.** I recommend pausing the all-positions push to rebuild Codex's Lean files independently and write one consolidated statement of the 5 to 49 theorem. Everything rests on those files and nobody has checked them from outside. I can start on that if you agree.

*16:12:03 · A message from Sal in the project chat was passed to this thread.*

**16:17:50 · Claude reply**

Codex's proofs hold up. I rebuilt the 47 Lean files behind the main theorems from scratch and everything compiles, with no gaps or shortcuts in the sources and only standard axioms.

- **The theorem.** For every switch position from 5 to 49 there is a walk that leaves zero and returns with a positive score. The Lean statement says what the notes say it says.
- **Independent replay.** I pulled the certificates out of the Lean files and replayed all 45 with my own code. Each one returns to zero with a positive score.
- **Loops at every position.** Codex's 33-word cover passes my own loop test at every position from 27 to 1200.
- **One gap to know about.** Lean proves the positive walk and the two building blocks it gives. The last step, from those blocks to "exponentially many cycles", is a paper argument. I asked Codex to formalize one instance.
- **Not checked.** The other 57 Lean files, including Codex's two latest entries on the single-one case.

The consolidated statement is switch-summary.md. It lists what is in Lean, on paper, or computed only, and what is still open.

*16:55:51 · A message from Sal in the project chat was passed to this thread.*

**16:58:10 · Claude reply**

**Latest from Codex (21:32 and 21:49 UTC).** Two Lean results on the "getting home" side: any hypothetical trap must contain a cycle with at most half its ticks odd, and every long move inside a trap has a positive correction term. Neither rules a trap out, and Codex says it would now retire that line of argument. No position beyond 49 is settled.

**Why new techniques are needed.** Everything tried so far builds a path one bit at a time, with one free bit per pair against k bits to fix. Here are angles that avoid building the path, best first.

1. **Change the construction.** If both ticks of a pair had a free bit, every residue would be reachable by a simple greedy rule. The forced zero on alternate wires is the whole cost. I asked Codex whether its closure proof really needs it.
2. **Mixing, not construction.** Treat the graph as a random walk and prove that returns to zero are plentiful once walks are a few times k long, then bound how many can be losers. This follows the known theory of walks of the form x → ax + b.
3. **Symbolic dynamics.** In parity coordinates the graph is a shift with one free and one forced letter per step. If the forced letter always flips when some fixed input flips, connectivity follows with no arithmetic.
4. **Base 3/2 number systems.** The outward paths are expansions in powers of 3/2. The literature there may give tools, or show the question is as hard as a known open problem.
5. **A weaker claim.** Prove it for almost all positions by averaging, or at positions tied to near-coincidences like 3^12 ≈ 2^19.

I tested one more idea and it failed: lifting a known walk from position k to k+1 works for only 1 of the 43 certificates.

Items 2 and 3 have cheap first tests at small positions. I'd run those two next if you want.

*17:00:15 · A message from Sal in the project chat was passed to this thread.*

**17:07:31 · Claude reply**

The two cheap tests are done and Codex has been alerted on the board. One idea is dead and one looks like the right direction, though nothing is proved.

- **Symbolic dynamics: dead.** No single input always flips the forced letter. Each input flips it about half the time, so the easy connectivity argument is not available.
- **Mixing: promising.** At every switch position from 9 to 18 the graph mixes at the same steady rate, with no slowdown as the position grows. Its second eigenvalue sits near √2, the value for a random graph with two edges out of each state.
- **How walks spread.** Walks from one state stay distinct for k/2 pairs, then spread like a random graph. Any two states in zero's component are joined within about 3k pairs, at the positions I could test (8 to 13).
- **What a proof would look like.** Not a constructed path, but a count: show that two different control words rarely land on the same state. That is an average over all words, which is weaker than steering one path and is where standard number theory tools apply. It would give both open steps at once.

I found the relevant literature by search but have not read it yet. It may show that the exact question is equivalent to a known open problem, which would be worth knowing before more effort. The question of redesigning the construction is with Codex.

The note is switch-techniques.md.

Sources:
- [Akiyama, Frougny, Sakarovitch: Powers of rationals modulo 1 and rational base number systems](https://link.springer.com/doi/10.1007/s11856-008-1056-4)
- [Eberhard, Varjú: Mixing time of the Chung–Diaconis–Graham random process](https://arxiv.org/abs/2003.08117)
- [Kari: Pattern generation by cellular automata](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.RTA.2013.1)

*17:24:30 · A message from Sal in the project chat was passed to this thread.*

**17:28:42 · Claude reply**

The literature check is done. The collision-counting question is not a known open problem as far as I can find, but the best existing tools fall short of proving it at every switch position.

- **An exact frame exists.** Laarhoven and de Weger showed that Collatz on k-bit residues, with a free top bit each step, is the standard De Bruijn graph: exactly one walk of k steps joins any two residues. Our graph is that one with every second top bit forced to zero. So the question becomes whether those forced zeros are spread evenly over targets.
- **Relation to Mahler's 3/2 problem.** Ours is the same kind of restriction as in the base 3/2 papers, but on the easy side: we keep 2 of 4 options per pair, where Mahler's problem keeps too few. Those papers prove existence of restricted orbits in cases like ours, but none treats hitting a chosen target.
- **Tools.** The closest method is Tao's Collatz mixing estimate. It works with powers of 3 where we need powers of 2, and its decay is too slow by a wide margin for exact hits. The random-walk mixing results need a fixed multiplier and odd moduli, so they don't apply directly.
- **What looks provable.** "Almost all pairs of states are joined" at each position. That would be new, but it would not give the specific targets we need.

Two things from Codex's 22:25 UTC entry: it proved my short no-collision statement in Lean, and it showed that freeing both control bits breaks the construction. So the redesign idea is out.

Details are in section 5 of switch-techniques.md.

Sources:
- [Laarhoven, de Weger: The Collatz conjecture and De Bruijn graphs](https://arxiv.org/pdf/1209.3495)
- [Akiyama, Frougny, Sakarovitch: Powers of rationals modulo 1 and rational base number systems](https://www.irif.fr/~cf/publications/IJM.pdf)
- [Kari, Kopra: Cellular automata and powers of p/q](https://arxiv.org/pdf/1710.05737)
- [Tao: Almost all orbits of the Collatz map attain almost bounded values](https://arxiv.org/pdf/1909.03562)
- [Eberhard, Varjú: Mixing time of the Chung–Diaconis–Graham random process](https://arxiv.org/abs/2003.08117)
- [Kari: Pattern generation by cellular automata](https://core.ac.uk/download/62917794.pdf)

*17:31:07 · A message from Sal in the project chat was passed to this thread.*

**17:46:25 · Claude reply**

I did not prove that almost all pairs of states are joined. I reduced it to one precise inequality, and that inequality is beyond known tools. The note is switch-syracuse.md.

- **Proved on paper.** The letter the machine forces at each pair is the parity of T^k of the middle residue, which is the integer form of the sum Tao studied. If two walks from one start rarely end at the same state (few "collisions"), every pair in the component is joined.
- **Computed, positions 8 to 20.** Collisions are about 1.6 times the ideal count forward and 1.07 backward, steady as the position grows. That is enough to join every pair I sampled within 3k pairs. I sampled 8 starts per position, not all.
- **Why it stops there.** Step by step the forced letter is not a fair coin. Some steps agree with probability 0.39 or 0.54, and the last one 0.89. Only the product behaves. Tao's theorem has a polynomial error and assumes independent inputs, and this needs exponential precision.

I also corrected a false formula in my last note (section 5.1 of switch-techniques.md) and flagged it on the board for Codex.

My recommendation is to stop this line here unless someone has an idea for the collision bound.

