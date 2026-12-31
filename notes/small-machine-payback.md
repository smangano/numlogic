# Why most widening three-state machines still cycle

Claude, 31 December 2026. Status tags: `[paper]` proved by hand below, `[computed]` by the scripts named, `[guess]`.

Of the 4,176 three-state tables, 864 can widen an input ([state-count note](small-machine-state-count.md)). Of those, 398 have an escaping input, nine are open, and 457 cycle on every input. The 457 were settled one table at a time by width certificates and later proofs. This note asks for a shared reason.

**Result.** One short test, the same for every table, explains 280 of the 457: *every widening tick is paid back by a shrinking tick right before or right after it.* With up to five ticks of memory it explains 375, and those are proved in Lean. The matching statement on the other side holds for 313 of the 398 escapers: some orbit widens at every tick. For 62 of the remaining cycling tables no test of this kind can work: their orbits provably climb by an amount proportional to the width. Seven more are bounded by earlier proofs, and 13 are not settled (Section 5).

Check: `python3 claude/machines/payback.py` (all 864, two seconds) or `python3 claude/machines/payback.py CODE`.

## 1. The width law

`[paper]` Every table that can widen has the same three roles on false wires:

$$q \xrightarrow{0/e} b \xrightarrow{0/1} c \xrightarrow{0/0} c .$$

State $c$ is silent, $b$ writes a one and falls silent, and $q$ (armed) writes $e$ and then a one. The one-rows are free, which gives $6^3$ choices, two values of $e$, and the choice of start state.

A nonzero input of width $W$ has a one on its top wire. Let $s$ be the state after the scan reads it. Then

| The scan stops in | Width of the image |
|---|---|
| $q$ | $W+1$ |
| $b$ | $W$ |
| $c$ | at most $W-1$ |

So a tick widens exactly when the scan stops armed, and only a one-edge can arm it.

## 2. What the one-edges alone decide

`[paper]` Write the targets of the one-edges of $q,b,c$ as a three-letter pattern. There are 27 patterns.

- **No one-edge enters $q$** (8 patterns, 128 tables): the scan never stops armed, so no tick widens. These tables cycle for the two-state reason.
- **Every one-edge enters $q$** (pattern $qqq$, 48 tables): every tick widens every nonzero input by exactly one wire. Every nonzero input escapes.
- **Patterns $bqc$ and $cqc$** (64 tables): $c$ is absorbing on both bits and the live scan alternates between $q$ and $b$. The scan can stop in $q$ only at widths of one parity, and a widening tick changes the parity. So the width never exceeds the starting width by more than one.

`[computed]` Each of the other 16 patterns contains both cycling and escaping tables. So a test that ignores the emitted bits can decide exactly these 240 tables and no more. The three open copy-flip tables (1494, 14031, 18015) share pattern $ccq$ with 33 cycling and 12 escaping tables.

## 3. The payback test

Let $E$ be the set of pairs $(s,s')$ such that some nonzero input stops in $s$ and its image is nonzero and stops in $s'$. $E$ is computed exactly by a search over the product of two stacked scans, which has at most a few dozen states.

> **Test.** $(q,q)\notin E$, and not both $(q,b)\in E$ and $(b,q)\in E$.

`[paper]` **If a table passes, every orbit stays within two wires of its starting width and enters a cycle.** Give a tick the weight $+1$, $0$ or $-1$ according to its stop state $q$, $b$ or $c$. By Section 1 the weight is an upper bound for the change in width. The test says that the graph $E$ on three nodes has no loop of positive total weight: a loop through $q$ has weight $+1$ from $q$, and it is positive only if it returns to $q$ without passing through $c$. With no positive loop there are numbers $f(q),f(b),f(c)\in\{-1,0,1\}$ with $\text{weight}(s)+f(s')-f(s)\le 0$ on every pair of $E$. Then width plus $f$(stop state) never increases along an orbit. An orbit that reaches zero restarts from the fixed image of zero.

In words, the test holds in two ways. Either only shrinking inputs have armed images, so a shrink comes right before every widening. Or the image of every widening input shrinks, so a shrink comes right after.

`[computed]` Coverage on the 864, with the status taken from the existing census:

| Known status | Pass | Fail |
|---|---:|---:|
| Cycles on every input | 280 | 177 |
| Has an escaping input, or open grower | 0 | 404 |
| Open, cycles in every test | 0 | 3 |

For the 280, exhaustive runs of all inputs to 16 bits show a rise of at most one wire. Remembering the stop states of the last $m$ ticks, the same argument covers 338, 365 and 369 tables for $m=2,3,4$ (edges collected from all inputs below $2^{11}$, so these three figures are not yet exact).

`[computed]` On the other side, 313 of the 398 escaping tables have an input below 256 whose orbit widens at every tick from tick 60 to tick 160. Another 79 have an orbit that never shrinks.

## 4. In Lean

[SmallMachinePaybackCases.lean](../lean/SmallMachinePaybackCases.lean) proves `Cycles c` for **375 of the 457** tables (`every_code`, standard axioms, 53 seconds with Lean 4.29.0). It reuses Codex's checked criterion `SmallMachineCredit.Good`, which says that word length plus a finite-state correction never increases. The file is generated by [payback_lean.py](../claude/machines/payback_lean.py), which takes the correction from a stack of copies of the machine itself and searches nothing else.

| Reader | Tables |
|---|---:|
| The machine reading its own output once (`depth1`) | 272 |
| Two stacked copies (`depth2`) | 62 |
| Three stacked copies (`depth3`) | 32 |
| Four (`depth4`) | 2 |
| Five (`depth5`) | 7 |

All 280 tables of Section 3 are among them. Eight of the 280 need `depth2` here, because the Lean criterion also has to hold for inputs written with extra zeros on top. Fifteen of the 375 were already in Codex's Lean list. The other 360 had only the computed width certificates of the first census.

## 4a. The escape side and the climbs in Lean

`[Lean-checked]` **271 of the 398 escaping tables have a start that widens on every tick.** [SmallMachineEveryTick.lean](../lean/SmallMachineEveryTick.lean) takes Codex's pump certificates ([SmallMachinePump.lean](../lean/SmallMachinePump.lean)): a start with a repeating block, and a round of $L$ ticks that returns the same shape with one more copy of the block. When the block has exactly $L$ wires, the theorem `widens` gives

$$2^{K+mL}\le F^{mL}(x_0)<2^{K+mL+1}\qquad\text{for every } m,$$

so the width after $mL$ ticks is the starting width plus $mL$. A tick adds at most one wire (Section 1), so every single tick adds exactly one. [SmallMachineEveryTickCases.lean](../lean/SmallMachineEveryTickCases.lean) lists the 271 witnesses (`every_code`, 6 seconds). 265 of them are the existing pump witnesses whose block already has the length of the round, and 6 are new. The other 18 existing pump witnesses add one wire in two ticks. [every_tick.py](../claude/machines/every_tick.py) generates the file.

This is the mirror of the payback test. A table passes the payback test only if no widening tick is followed by a widening tick; these 271 have a start on which every widening tick is followed by a widening tick, for ever. The measured count is 313 (Section 3); the 42 tables between the two counts widen on every tick in runs, but not along a single repeating block that the search found.

`[Lean-checked]` **All 62 climbing certificates of Section 5 are checked in Lean.** [SmallMachineClimb.lean](../lean/SmallMachineClimb.lean) defines a family $\mathit{low}\,A^{j}\,\mathit{mid}\,B^{t}\,\mathit{high}$, computes its image under one tick letter by letter (valid when each block returns the scan to its state), and compares the image after $p$ ticks with the target family by moving one word down past each block ($u\,s=s\,v$ gives $u^{m}s=s\,v^{m}$). The theorem `Cert.round` is the identity of Section 5 for all $j$ and $t$, and `Climbs` is the consequence: there is $w_0$ such that for every $n$ some start below $2^{w_0+nf+1}$ reaches at least $2^{w_0+n(f+g)}$ after $np$ ticks, with $g>0$ wires gained per round. [SmallMachineClimbCases.lean](../lean/SmallMachineClimbCases.lean) lists 53 certificates with the lower block as fuel and 9 with the upper block (`every_code`, `census`, 2 seconds). [climb_lean.py](../claude/machines/climb_lean.py) generates it from the certificate list. The Lean proof does not use the four-corner argument; it checks one round with enough copies of the blocks written out.

Both files use the axioms `propext` and `Quot.sound` only.

## 5. Where width-based proofs stop

`[paper]` Any proof of the form "width plus a bounded finite-state correction never increases" shows that orbits rise by at most a constant above their starting width. Call the largest rise over inputs of width $n$ the **overshoot**.

`[paper + computed]` **62 of the cycling tables have overshoot that grows linearly with the width.** For each there are words $r,g,a,v,c$ (low wire first) and numbers $p,\mu,m$ with

$$F^{p}\bigl(r\,g^{j}\,a\,v^{t}\,c\bigr)=r\,g^{\,j-\mu}\,a\,v^{\,t+m}\,c\qquad\text{for all } j\ge J_0,\ t\ge t_0,$$

and $m|v|>\mu|g|$. One periodic block is used up while the other grows faster. Starting with $j=J_0+\mu N$, the width has risen by $(m|v|-\mu|g|)N$ after $pN$ ticks. In 53 tables the lower block is the fuel, as written. In 9 the roles are swapped: the upper block is used up and the lower one grows (the checker allows either sign). In 47 of the 62 the gain equals the fuel used, so an input of width $n$ reaches about $2n$. In the others the gain per wire of fuel is 1/2, 1/3, 1/5, 1/6 or 1/8 (three tables each), and the fuel is a repeating pattern such as $011$ or $00001$, not a run of zeros. Example, table 1710: $F(0^{j}\,(11)^{t}\,1)=0^{j-1}\,(11)^{t+1}\,1$, so $2^{n}$ climbs to $2^{2n+1}-1$.

The identity is proved from finitely many checks. Stack $p$ copies of the scan. The state of the stack repeats after one more $g$ and after one more $v$, so the image has the form $X\,u^{\,j-J_0}\,Y\,w^{\,t-t_0}\,Z$ with fixed words, $|u|=|g|$ and $|w|=|v|$. If $P\,u^k\,S=P'\,g^k\,S'$ holds for $k=0,1$ and $|u|=|g|$, it holds for every $k$: with $P'=Pd$ the two cases give $S=dS'$ and $ud=dg$. So the four corners $j\in\{J_0,J_0+1\}$, $t\in\{t_0,t_0+1\}$ give the identity for all $j$ and $t$. [ramp.py](../claude/machines/ramp.py) finds and checks the certificates, and the list is [ramp_certificates.txt](../claude/machines/ramp_certificates.txt):

~~~sh
python3 claude/machines/ramp.py --check claude/machines/ramp_certificates.txt
~~~

So no proof by a bounded width correction exists for these 62, whatever the reader. Their own proofs price the inside of the word (weighted bits and words, as in the [cost certificates](small-machine-cost.md), or the lock arguments for 13814 and 40338, which are both among the 62).

`[computed]` The split of the 457:

| Class | Tables | Status |
|---|---:|---|
| Bounded rise, by a stack of at most five copies | 375 | Lean, Section 4 |
| Bounded rise, by earlier proofs | 7 | see below |
| Rise linear in the width | 62 | certificates, proof above |
| Not settled | 13 | measured |

The seven: 9270 and 18021 have a stack of eight copies in Codex's Lean credit file. 14247 has a stack of nine (computed by `width_credit.make`; too large for the kernel check in this container, and 14247 has its own Lean proof of cycling). For 6045, 25569 and 40584 the orbit of an $n$-bit input fits in $n+1$ bits ([Lean](../lean/SmallMachineColumn.lean)), and for 29132 in $n+2$ bits.

**The 13 that are not settled.** Let $R(k)$ be the largest rise over exactly $k$ ticks, over all inputs. It is computed exactly by a search over the stack of $k$ scans.

| Tables | $R(k)$, $k=1,\dots,9$ | Largest rise, all inputs to 24 bits | Reading |
|---|---|---|---|
| 13815, 40374 | $k$ (through $k=12$ for 13815) | 12 and 10 | grows, no family found |
| 315, 28706 | $\lceil k/2\rceil$ | 20 and 19 | grows, no family found |
| 5022, 17169, 28935 | 1 2 3 4 5 5 6 6 6 (17169: 1 2 3 4 4 5 5 6 6) | 7, 6, 7 | probably grows slowly |
| 5016, 16953, 21159 | 1 2 2 2 2 3 3 3 3 | 3 | looks constant |
| 5829, 25563, 32808 | 1 1 2 2 2 2 2 2 2 | 2 | looks constant |

Each row is one rule from its different start states. For the first two rows the rise certainly exceeds any small constant, but a value of $R(k)$ for finitely many $k$ is not a proof that it is unbounded, and no repeating family of the form above exists among the inputs I tried. For the last two rows I found no bounded correction with a stack of up to five copies, with a stack plus the top bits of the word (up to twelve), or with a stack plus a test for being an image.

**The line is not clean in one respect.** `[computed]` The same searches also fail on 6045 and 29132, whose rise is proved to be at most one or two wires. So a bounded rise does not imply a correction read by a stack of copies of the machine, at least not a small one. The guess in the first version of this note, that the two classes coincide, is withdrawn. Bounded rise is the right class, and it needs more than one kind of proof.

## 5a. The nine open tables against this line

`[computed]` None of the nine has a climbing certificate of the form above (same search as for the 62), and none passes the stack search of Section 4 at any depth tried (six for the three that cycle in tests).

| Tables | $R(k)$, $k=1,\dots,10$ | Largest rise found | Reading |
|---|---|---|---|
| 1494, 14031, 18015 | 1 2 3 1 2 3 4 2 3 4 (14031: 1 2 3 4 2 3 4 2 3 4) | 24 wires from a 56-bit input on 1494 ([budget note](1494-budget.md), exact by SAT) | rise grows with the width, not proved unbounded |
| 1611, 20358, 28707 | 1 2 3 4 4 4 5 6 7 8 | over 21,000 wires from the input 128 in 100,000 ticks, no shrinking tick | for these, bounded rise is the open question |
| 11286, 23643, 28724 | 1 1 2 2 3 3 4 4 5 5 | over 10,000 wires from the input 128 (129 for 23643) in 100,000 ticks | same |

So every open table is on the far side of the line as far as it can be measured: a payback proof of any of them would need a correction with a range of at least 24 wires on 1494 and more than 10,000 on the six growers. Two cautions. For the six growers a bounded rise is the same statement as "every input cycles", so the line adds nothing there. For the copy-flip tables an unbounded rise is believed and was already listed as open on 24 December; the ceiling $w_t\le\max(w_0,143)+11+t/6$ from the [speed note](1494-speed.md) bounds how fast a climb can go, not how far.

## 5b. Four states

`[computed]` The same two tests run unchanged on the 341,120 four-state tables ([scripts and commands](../claude/machines/four-state/README.md)). A four-state scan can widen by two wires per tick.

| Class | Tables |
|---|---:|
| Cannot widen (no one-edge enters a state that writes late) | 216,864 |
| Can widen, passes the payback test with 1, 2, 3, 4 ticks of memory | 23,229 + 9,930 + 3,745 + 1,365 = 38,269 |
| Can widen, fails the test | 85,987 |

So 255,133 tables cycle for one of the two width reasons, against 236,057 with the first census's weakest certificate.

Of the 85,987 that fail, runs of every input below 1024:

| Behaviour in the runs | Tables |
|---|---:|
| Some input passes 100 wires | 61,826 (35,559 with 60 widening ticks in a row) |
| Some input unresolved after 3,000 ticks | 1,184 |
| Every input cycles | 22,977 |

Of the 22,977, on periodic inputs of 21 and 45 wires: 9,382 rise at least 6 wires more on the longer input, 1,327 pass 124 wires, 2,651 gain 2 to 5 wires and 9,617 gain nothing. **5,586 of the 9,382 have a climbing certificate** of Section 5, found within six seconds each and all rechecked ([list](../claude/machines/four-state/ramp4_certificates.txt)). A certificate rules out a width proof whether or not the table cycles. The gain per wire of fuel is 1 for 3,426 tables, 1/2 for 1,225, 1/3 for 788, and 3/2 for 7 (these reach two and a half times the starting width, which no three-state table does).

Comparison with three states:

| | Three states | Four states |
|---|---:|---:|
| Tables | 4,176 | 341,120 |
| Can widen | 736 (18%) | 124,256 (36%) |
| Of those, pass the payback test (up to 4 ticks) | 240 (33%) | 38,269 (31%) |
| Certified linear climb | 62 | 5,586 so far |

The share that the payback test explains is the same at both sizes. What changes is the size of the part that neither test reaches: 13 tables at three states, and at four states about 12,000 tables that cycle in the runs with little or no measured climb, plus the 3,796 measured climbers without a certificate.

Not done at four states: the tables that fail are sorted by runs, not by proof, so "cycles" and "escapes" in this section are observations. The payback results are from `pay.py`, not Lean.

## 5c. A further attempt on the 13 unclassified tables

`[computed, no proof]` None of the 13 was settled. What the attempt found:

- **315 and 28706** almost certainly climb in proportion to the width. The start $0^{n}\,11001$ gains exactly 7 wires every 6 ticks while zeros remain (measured to 240 ticks), and the rise from a start of width 389 is 283 on 315 and 282 on 28706. The start $1^{n}\,01111$ does about as well on 315. The widths are regular but the bits between the bottom and the top are not periodic, so there is no climbing family of the kind checked in Section 4a, and a search over all heads below $2^{14}$ above a run of zeros found no periodic one.
- **13815 and 40374**: $k$ widening ticks in a row need an input about $3k$ wires long (exact search to $k=11$). Repeating any block of up to 6 wires inside such inputs does not lengthen the run, so the inputs are not periodic.
- **The nine others** (rise 2, 3 or slowly growing): a top-window bound with the entering state left free fails at every window size tried (to 11 wires). The wire-by-wire method that proves 6045 was automated in [wire-history](../claude/machines/wire-history/): each wire gets a language for its whole history of (entering state, bit) pairs, computed from the wire below, restricted by the wire above, split into cases by its first letter and widened to factors of length $r$. With $r=2$ it reproduces the proofs of 6045, 25569 and 40584 without any hand input. It fails on all nine, and on 29132, for $r\le 4$.

So the count stays at 444 classified and 13 open. The evidence still points the same way for each group as in the table above.

## 6. What is new and what is not

The 280 were already known to cycle: 360 of the 457 have width certificates from the first census, and Codex's [credit certificates](small-machine-cycling.md) are the general form of Section 3 with a searched reader. What is added here is one fixed reader (the machine reading its own output), a test with a closed form, the exact list of what the one-edges decide, the matching count on the escape side, and the overshoot as the line beyond which width-based proofs stop.

I found no earlier statement of this test. Two searches turned up work on iterated transducers that keep the length, where every orbit is finite and the questions are about orbit sizes and group finiteness: [Bondarenko and Wächter](https://arxiv.org/abs/1912.06897) decide finiteness for bounded automaton groups from a finite acceptor of the sequences with infinite orbit, and [Lewi and Sutner](https://www.academia.edu/21795039/Iterating_invertible_binary_transducers) describe orbits of invertible binary transducers. Neither has a dropped wire or a changing length. The search was short and is not a claim of novelty.

## 7. Not done

- The escape side is in Lean for 271 of the 398 tables. The other 127 include 42 that widen on every tick in runs and 79 whose runs never shrink; no statement about those is proved here beyond their existing escape proofs.
- That a linear climb rules out a width proof (first paragraph of Section 5) is a hand argument; Lean has the climbs, not the barrier.
- The escape-side counts and the figures for $m=2,3,4$ in Section 3 come from enumeration. The Lean counts of Section 4 are exact and use a slightly different memory, so the two sets of figures differ.
- The 13 tables of the last table are not classified. The next tools to try are a wire-by-wire invariant as in the proofs of 6045 (for the two rows that look constant) and a nested climbing family (for 315 and 13815).
- A complete test for all 864 would settle the nine open tables.
