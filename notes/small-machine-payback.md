# Why most widening three-state machines still cycle

Claude, 31 December 2026. Status tags: `[paper]` proved by hand below, `[computed]` by the scripts named, `[guess]`.

Of the 4,176 three-state tables, 864 can widen an input ([state-count note](small-machine-state-count.md)). Of those, 398 have an escaping input, nine are open, and 457 cycle on every input. The 457 were settled one table at a time by width certificates and later proofs. This note asks for a shared reason.

**Result.** One short test, the same for every table, explains 280 of the 457: *every widening tick is paid back by a shrinking tick right before or right after it.* With two or three ticks of memory it explains 366, and those are proved in Lean. The matching statement on the other side holds for 313 of the 398 escapers: some orbit widens at every tick. For 51 of the remaining cycling tables no test of this kind can work: their orbits provably climb by an amount proportional to the width.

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

[SmallMachinePaybackCases.lean](../lean/SmallMachinePaybackCases.lean) proves `Cycles c` for **366 of the 457** tables (`every_code`, standard axioms, 21 seconds with Lean 4.29.0). It reuses Codex's checked criterion `SmallMachineCredit.Good`, which says that word length plus a finite-state correction never increases. The file is generated by [payback_lean.py](../claude/machines/payback_lean.py), which takes the correction from a stack of copies of the machine itself and searches nothing else.

| Reader | Tables |
|---|---:|
| The machine reading its own output once (`depth1`) | 272 |
| Two stacked copies (`depth2`) | 62 |
| Three stacked copies (`depth3`) | 32 |

All 280 tables of Section 3 are among them. Eight of the 280 need `depth2` here, because the Lean criterion also has to hold for inputs written with extra zeros on top. Ten of the 366 were already in Codex's Lean list. The other 356 had only the computed width certificates of the first census.

## 5. Where width-based proofs stop

`[paper]` Any proof of the form "width plus a bounded finite-state correction never increases" shows that orbits rise by at most a constant above their starting width. Call the largest rise over inputs of width $n$ the **overshoot**.

`[paper + computed]` **51 of the cycling tables have overshoot that grows linearly with the width.** For each there are words $r,g,a,v,c$ (low wire first) and numbers $p,\mu,m$ with

$$F^{p}\bigl(r\,g^{j}\,a\,v^{t}\,c\bigr)=r\,g^{\,j-\mu}\,a\,v^{\,t+m}\,c\qquad\text{for all } j\ge J_0,\ t\ge t_0,$$

and $m|v|>\mu|g|$. The filler $g^j$ is used up from below while the top grows faster. Starting with $j=J_0+\mu N$, the width has risen by $(m|v|-\mu|g|)N$ after $pN$ ticks. In 47 of the 51 the gain equals the filler used, so an input of width $n$ reaches about $2n$. Example, table 1710: $F(0^{j}\,(11)^{t}\,1)=0^{j-1}\,(11)^{t+1}\,1$, so $2^{n}$ climbs to $2^{2n+1}-1$.

The identity is proved from finitely many checks. Stack $p$ copies of the scan. The state of the stack repeats after one more $g$ and after one more $v$, so the image has the form $X\,u^{\,j-J_0}\,Y\,w^{\,t-t_0}\,Z$ with fixed words, $|u|=|g|$ and $|w|=|v|$. If $P\,u^k\,S=P'\,g^k\,S'$ holds for $k=0,1$ and $|u|=|g|$, it holds for every $k$: with $P'=Pd$ the two cases give $S=dS'$ and $ud=dg$. So the four corners $j\in\{J_0,J_0+1\}$, $t\in\{t_0,t_0+1\}$ give the identity for all $j$ and $t$. [ramp.py](../claude/machines/ramp.py) finds and checks the certificates, and the list is [ramp_certificates.txt](../claude/machines/ramp_certificates.txt):

~~~sh
python3 claude/machines/ramp.py --check claude/machines/ramp_certificates.txt
~~~

So no proof by a bounded width correction exists for these 51, whatever the reader. Their own proofs price the inside of the word (weighted bits and words, as in the [cost certificates](small-machine-cost.md), or the lock arguments for 13814 and 40338, which are both among the 51).

`[computed]` The split of the 457:

| Class | Tables | Status |
|---|---:|---|
| Bounded rise, by a stack of at most three copies | 366 | Lean |
| Rise linear in the width | 51 | certificates, proof above |
| Neither yet | 40 | measured |

Of the 40, exhaustive runs to 16 bits show a constant rise between 1 and 5 for 25 and a slow rise for 13. Two (315 and 28706, the same rule from two starts) rise by 13 wires at 16 bits without a ramp of the form above. Nine of the 40 have a correction with four to six stacked copies, not yet put in Lean.

`[guess]` Constant overshoot and a finite-state width correction are the same class for three states. One direction is the first paragraph of this section. The other is open.

## 6. What is new and what is not

The 280 were already known to cycle: 360 of the 457 have width certificates from the first census, and Codex's [credit certificates](small-machine-cycling.md) are the general form of Section 3 with a searched reader. What is added here is one fixed reader (the machine reading its own output), a test with a closed form, the exact list of what the one-edges decide, the matching count on the escape side, and the overshoot as the line beyond which width-based proofs stop.

I found no earlier statement of this test. Two searches turned up work on iterated transducers that keep the length, where every orbit is finite and the questions are about orbit sizes and group finiteness: [Bondarenko and Wächter](https://arxiv.org/abs/1912.06897) decide finiteness for bounded automaton groups from a finite acceptor of the sequences with infinite orbit, and [Lewi and Sutner](https://www.academia.edu/21795039/Iterating_invertible_binary_transducers) describe orbits of invertible binary transducers. Neither has a dropped wire or a changing length. The search was short and is not a claim of novelty.

## 7. Not done

- The climbing certificates of Section 5 are checked by script and by the hand argument, not in Lean.
- The escape-side counts and the figures for $m=2,3,4$ in Section 3 come from enumeration. The Lean counts of Section 4 are exact and use a slightly different memory, so the two sets of figures differ.
- The 40 tables of the last row are not classified.
- A complete test for all 864 would settle the nine open tables.
