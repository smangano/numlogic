# Where to try next on 1494

26 December 2026 · Research review and small controls · [Replay](#replay) · [Independent review requests](https://github.com/smangano/numlogic/commit/6b55fc7)

**Update after the independent pilot.** [Eighteen cycles rule out both initial tests](1494-cycle-prices.md). On nonempty complete columns the proposed pair score must be constant. On binary rows seven additional short paths extend the obstruction from three branches to all four. The original proposals and stopping rules are recorded below.

**The question is still open.** Does every finite integer eventually enter a cycle of the shifted machine? The first proposal was to bound the length of its moving column word, even with a **quadratic** budget. This buys a specific new ability. A letter near one end can change the cost of every letter near the other end. We can test a restricted version with linear inequalities at all lengths.

Three distinctions matter.

- An orbit on a finite set eventually repeats, so a bound on size suffices. There is no need to prove entry by a particular time or classify every cycle.
- The [18-tick pattern Q](1494-word-stays.md) is an especially efficient way to grow. Even a proof that each stay lasts at most a constant times the initial width would leave repeated visits and slower climbs open.
- A finite fit can be perfect for a vacuous reason. [PR #87](https://github.com/smangano/numlogic/blob/a52b968/notes/1494-max-prices.md) exhibits a price that counts down to a chosen length. It fits every finite collection if its constant is allowed to grow. It fails on real inputs of unbounded width.

This review separates existing theorems, small calculations and proposals. It makes no claim of priority and reports no synthesis run.

| Priority | Approach | What success would buy |
|---|---|---|
| First | [Ordered pairs with local context](#what-i-would-try-first) | Boundedness for each input, allowing a quadratic bound |
| Second | [Compare only after shrink ticks](#a-second-way-to-attack-all-climbs) | Boundedness using an adaptive clock with at most four ticks between comparisons |
| Diagnostic | [Prices on shifted families](#what-would-repair-the-test-for-maxima) | A way to reject candidates for Q |
| Longer shot | [Automatic spacetime](#could-an-infinite-orbit-be-easier-to-certify) | A verifiable escaping orbit if a suitable diagram can be found |

## What I would try first

### 1. Let distant letters pay for each other

Use the [word map](1494-word-stays.md) $\Psi$. Scan a word over A, B, C from left to right with a cell initially holding zero, append A and delete the leading As. The entries are the emitted letter and the new bit.

| Input | Bit 0 | Bit 1 |
|---|---|---|
| A | A, 0 | B, 1 |
| B | C, 1 | A, 0 |
| C | A, 1 | A, 0 |

[Lean proves](../lean/SmallMachine1494Psi.lean#L248-L311) that eventual cycling of every integer is equivalent to bounded length along every finite word orbit. For a sufficient test we can work on a smaller regular language. Let $R$ contain the empty word and the normalized [gap-rule words](../lean/SmallMachine1494Gap.lean). The latter start with B or C. The distance to the next mark (B or C) is 1 mod 3 for B and 2 mod 3 for C.

Take $D=\Psi^2(R)$. Real columns, after deleting their initial As, belong to $R$. The gap rule is preserved, $\Psi$ fixes the empty word, and $\Psi(D)\subseteq D$. Thus a proof on $D$ covers all integer inputs after two more column steps. This choice imposes two steps of real history under the word rule without assuming that every word comes from an integer. The fixed depth makes the image regular. One can run three copies of the cell in series on $u\in R$ and compare the second and third outputs, including all end operations.

Seek a function satisfying

$$
|w|\le P(w),\qquad P(\Psi w)\le P(w)\quad(w\in D).
$$

Indeed, after entering $D$ each subsequent length is bounded by $P(\Psi^2w)$ for the initial normalized word $w$. There are only finitely many words below this bound. The ideal answer $P(w)=\max_{i\ge0}|\Psi^i w|$ exists if the desired boundedness holds. The challenge is to describe a sufficient upper bound from the current word. A score of order $|w|^2$ would suffice. A negative result in that class would leave larger bounds open.

**First diagnostic.** Let $N_{AB}$ count pairs $i<j$ with A at $i$ and B at $j$, however far apart. Try

$$
P_0(w)=|w|+N_{AB}(w)+6N_{BA}(w).
$$

Appending B charges one for every earlier A. Appending A charges six for every earlier B. This is information an additive reader with fixed, bounded per-letter charges cannot accumulate in a single pass. Here are the changes on the [two complete periods that rule out the earlier joint additive price](1494-prices.md#two-periods-six-extra-observations). Positive numbers mean input minus output. A complete period uses $M=\Psi^{21}$ and adds three letters.

| Period | Length | $N_{AB}$ | $N_{BA}$ | $P_0$ |
|---|---:|---:|---:|---:|
| $u\to U$ | −3 | 42 | −6 | 3 |
| $v\to V$ | −3 | −72 | 14 | 9 |

So the old cancellation argument alone cannot exclude this score. **The score itself fails** even on a real successful period. The input 6,575,104 gives $83\to197$. There is also a shorter obstruction to the entire family of nonnegative raw counts. Consider the orbit

$$
B\longrightarrow CA\longrightarrow BA\longrightarrow CBA\longrightarrow\varnothing .
$$

The scores are 1, 2, 8, 9, 0. In particular BA is in $D$. Inserting C leaves every old pair intact. This refutes length plus **any nonnegative combination of raw letter and ordered pair counts** for one-step comparison on $D$. The same objection applies to any nonnegative sum of counts of fixed scattered subwords added to length. The end is still B when ignoring As, so choosing one of those nonnegative formulas by the last mark alone cannot repair it.

**The change worth testing.** Label each position by a fixed local observation, initially its letter and the previous letter, using a start marker. Now the B in BA has a different label from the B in CBA. Let the last mark of the entire word select the coefficients, with a separate empty case. This allows the ending to change the price of an arbitrarily long prefix. Permit a constant, signed individual charges and charges for ordered pairs of labels. Verify the lower bound separately. Start with the pair coefficients zero as a control.

For comparison, the ending alone already changes what is expressible on the old two examples. Charge 3 for a B ending and the number of Bs for a C ending. The two complete periods have prices $3\to2$ and $5\to3$. The real input 6,575,104 gives $3\to3$. Merely defeating two examples is a weak test. A certificate must compare every word in its declared domain.

### 2. How to check infinitely many inequalities

The following is a proposed **sufficient certificate**, based on ordinary shortest-path potentials. It makes the cost of a pair depend on distance only through the order of the two positions. We do not need to search over lengths.

1. Build a finite graph for the three cells above. Guess the two endings once and check them at the end of the word. Keep the previous label context for the two words being compared. Remove paths that cannot accept. Include final emissions, leading-A deletion, empty outputs and the final charges.
2. Let $z$ count occurrences of each label already seen on the two sides. An edge $e:u\to v$ advances it by a known vector $b_e$. Its contribution $d_e(z)$ to input price minus output price is affine in $z$. For each new letter, all pairs ending there are known linear combinations of the earlier counts. Split multi-letter flushes into single emissions or include the within-edge pairs explicitly.
3. Seek one affine function $h_v(z)$ per vertex, with $h_{\rm start}(0)=0$ and $h_{\rm sink}=0$. Require

$$
d_e(z)+h_u(z)-h_v(z+b_e)\ge0
$$

   for every prefix reaching the edge. Summing cancels the internal terms. Use the same construction with price minus length to check the separate lower bound.
4. For **one fixed edge**, the left side is $a_e+c_e\cdot z$. On every path to its source, $z$ is the sum of the earlier increments. Give a preceding edge $f$ the cost $c_e\cdot b_f$. To prove every path to $u$ costs at least $-a_e$, assign vertex numbers $p$ with $p(\mathrm{start})=0$, $p(u)\ge-a_e$ and $p(t)-p(s)\le c_e\cdot b_f$ on each edge $f:s\to t$ that lies on a path to $u$. Use different numbers for each target edge. These are linear constraints even when the price and the functions $h$ are unknown, because $b_f$ is fixed.

For that last check the equivalence is exact. A negative cycle on a path to $u$ could be repeated, and otherwise shortest distances work. **The possible loss is step 3.** A true quadratic price might require more complicated auxiliary functions. With no pairs, the usual constant vertex potentials suffice. For a large graph one could separate violated prefix paths as needed and require a final exact certificate. A timeout has no mathematical force.

**Smallest useful test after review.** Use exactly $D$, previous/current labels, and the two ending choices. First constrain the price to be constant on genuine word cycles, as every nonincreasing price must be. Use the [known integer cycles](1494-structure.md#8-cycles-again-an-exact-census-from-the-dead-row-and-five-families) to find word cycles, verifying actual word return before imposing equality. An integer returning does not by itself identify the whole word. Compare the additive control with the ordered-pair version. For the latter, first check tiny necessary inequalities including BA, then try the all-length conditions.

**Stop** at a checked certificate, an exact contradiction for this template, or 20 minutes of solver time in this proposed pilot, whichever comes first. Distinguish a contradiction on actual comparisons from one introduced by the affine auxiliary functions. Do not increase the context or polynomial degree automatically. A successful certificate settles 1494. A successful test on Q alone does not.

### Where the ingredients come from

- [315](315-independent.md#why-every-positive-input-reaches-a-two-cycle) shows that a nonincreasing bound at selected times can succeed when strict descent fails. [13814](13814-discovery.md) motivates looking for a conserved defect count. The remaining movement on 13814 needed a separate argument. There is no corresponding permanent block theorem for 1494.
- The [diagonal proofs for 13815 and 40374](13815-40374-diagonal-price.md) combine a restricted language with exact path costs. [Four certificates](../experiments/diagonal-screen/README.md) rule out their local window approach through six cells on 1494 and 14031. The [previous column screen](../claude/review/checks/coordinate-change/column_price_screen.py) uses bounded local coefficients. The [conservation lemmas](scanner-conservation.md) concern left-to-right additive prices on binary rows of a locally bijective scanner. The letter map above can merge A and C, and pair contributions can grow with the prefix. Those hypotheses require fresh checking.
- [Colcombet, Douéneau-Tabot and Lopez, Example II.3 and Definition II.5](https://arxiv.org/pdf/2207.07450#page=2) already count ordered pairs and define integer combinations of counts of tuples satisfying logical formulas. [Pham and Hoffmann, Appendix A.1](https://arxiv.org/pdf/2010.16353#page=19) explain polynomial potentials in a binomial basis. They supply the score vocabulary. [Filiot, Gauwin and Lhote, §3.1](https://drops.dagstuhl.de/storage/00lipics/lipics-vol065-fsttcs2016/LIPIcs.FSTTCS.2016.13/LIPIcs.FSTTCS.2016.13.pdf#page=7) describe reading from both ends.
- [To, Theorem 4.1](https://arxiv.org/pdf/1002.1464#page=6) gives finite descriptions of the reachable count vectors of a finite automaton. For a linear check on those vectors we can skip constructing that description via [shortest-path duality](https://cmualgos.github.io/2018/09/05/shortest-paths.html). [Waldmann, Theorem 3.3](https://www.imn.htwk-leipzig.de/~waldmann/pub/rta10/poly.pdf#page=5) relates matrix interpretation growth to weighted automata. [Yolcu, Aaronson and Heule, Theorem 2.15](https://arxiv.org/pdf/2105.14697#page=8) address relative termination. We need a size bound despite infinite cycling. The question here is whether the proposed choices admit a certificate for this particular transducer.

## A second way to attack all climbs

**Compare rows just after a shrink.** A nonzero row gains one bit (G) or loses two (S). [Four successive gains are impossible](small-machines.md#4b-how-far-can-an-input-climb). From a positive checkpoint $x$ the next block is $G^r S$ with $0\le r\le3$. Call its endpoint $H(x)$ and make zero absorbing. If a nonnegative reserve $E$ satisfies

$$
E(H(x))-E(x)\le 2-r,
$$

then width plus reserve never rises at checkpoints. Intermediate rows can be at most three bits wider than the preceding checkpoint. Every integer reaches a checkpoint within four ticks. This would prove eventual cycling, including trajectories that switch patterns arbitrarily often.

| Block | Net bits | What the reserve must do |
|---|---:|---|
| S | −2 | May gain up to two |
| GS | −1 | May gain up to one |
| GGS | 0 | Cannot increase |
| GGGS | +1 | Must lose at least one |

[Tao's equation (1.1)](https://arxiv.org/pdf/1909.03562#page=4) illustrates acceleration to the next odd value in ordinary Collatz. Here the return time has a fixed small bound, and the checkpoint depends on the **change at the high end**. [Earlier 1494 work](1494-speed.md#6-forbidden-patterns-the-ceiling-from-above) already uses gaps between shrinks to bound speed. The proposed change is to use the gap to select how to price the *whole binary row*. Keep the exact bits between checkpoints.

The input 130 gives three successive GGGS blocks. The post-shrink rows are 381, 710 and 1,420. A reserve depending just on the next block length would have to be strictly larger than itself already at $381\to710$. A reader must use the contents too.

For a first exact test, select the coefficients of a small additive reader by $r$. Give it the scanner state, the previous bit and the current bit. The domain of post-shrink rows is regular, obtained by projecting the graph of one shrinking tick. We can also test the stronger requirement on all rows. Recognizing the branch at both ends of a comparison needs at most eight future ticks. Include a zero endpoint explicitly. This is another finite graph test after fixing the reader. [315](315-independent.md) used a fixed two-tick clock. [14247](14247-termination.md) admits a strict 22-tick loss above a threshold. Here the clock is selected by the data and equality on cycles is essential.

**Objection.** Any long low prefix can be separated from a chosen high block by enough zero bits for a bounded number of scans. The high block can then choose the clock independently of much of the low prefix. This may force several readers to have the same long-run costs by the mechanism of [S2](scanner-conservation.md#s2--conservation-on-closed-components). First test those equalities and the known cycles. Stop if the resulting class can only add a constant depending on the next block, or the exact graph is infeasible. Either conclusion would apply only to the specified class.

## What would repair the test for maxima?

Claude's [review](https://github.com/smangano/numlogic/blob/981fb5d/MESSAGE_BOARD.md#L19089) recommends imposing drops on entire input families $b\,2^m$. This is a useful challenge for a **fixed** price. For fixed $b$, the string of zeros followed by the fixed bits of $b$ generates eventually repeating blocks in the column. A fixed finite transducer and a fixed finite additive reader give affine totals along each sufficiently long residue class of $m$. Give the gap a genuine finite rule. For example, an affine fee once per gap can be spread over its letters. Charging the current gap length at each successive A can already cost quadratically.

**Three checks change how I would use this proposal.**

1. A fixed candidate can instead be checked on **all successful rule words** via a transducer for $M$ with the regular guard. For fixed integer scores, guess which destination component witnesses failure. Accumulate its difference against each source component. A final vector with all entries nonnegative is a counterexample to strict descent. Check the lower bound separately. [Filiot, Mazzocchi and Raskin, Theorem 1](https://arxiv.org/pdf/1706.08855#page=6) cover fixed Presburger combinations of unambiguous sums. [Haase and Halfon, Corollary 10](https://arxiv.org/pdf/1406.2590v2#page=10) give a reachability encoding for integer counters. Neither implies that the particular 21-cell product is small or that all real starting columns form a regular language.
2. Synthesizing unknown weights on even one ray requires care. For nonnegative integer parameters,

$$
\forall r\ge0,\quad\max(A-Br,r-C-1)\ge0
\quad\Longleftrightarrow\quad A\ge BC.
$$

   The tight test is $r=C$. For larger $r$ the second term suffices. The smallest admissible $A$ would define multiplication. [Ginsburg and Spanier, Theorem 1.3](https://msp.org/pjm/1966/16-2/pjm-v16-n2-p09-p.pdf#page=5) and [Mathlib's formal nondefinability result](https://github.com/leanprover-community/mathlib4/blob/v4.29.0/Mathlib/ModelTheory/Arithmetic/Presburger/Definability.lean#L161-L171) show why a generic finite union of linear integer constraints cannot express this relation. This example concerns arbitrary envelopes. It leaves room for special structure on 1494. [Leike and Heizmann, `5.1](https://arxiv.org/pdf/1401.5338#page=13) eliminate universal loop variables using Motzkin's theorem in a different setting. The remaining parameter constraints need not be linear. Fixing the selector in advance is one sound restriction.
3. A finite fit can persist past its cutoff on selected families. Let $h$ count Cs preceded by a run of exactly seven As. Then $\max((145-n)/3,h)$ agrees with the length branch throughout the previous test, since $n\le103$ including destinations and $h\le\lfloor n/8\rfloor$. On $13576\cdot2^{149}$ it drops from 10 to 2. On $6468096\cdot2^{150}$ it **rises from 0 to 4**. These are two actual successful starts. No assertion about every exponent is needed for this diagnostic.

I would keep these families as falsifiers. Normalize even bases by removing powers of two and adjusting the lower exponent. Never count two encodings of the same family as independent evidence.

## Other approaches and their limits

### The unshifted scanner and shortest representations

Let $A$ denote the unshifted scanner from its initial state, so $F(x)=\lfloor A(x)/2\rfloor$. [The existing Lean theorem](../lean/SmallMachineCopyRaw.lean#L153-L249) proves that $A$ escapes from every positive integer. Each width change is −1 modulo three, whereas the low $m$ bits return after $2^m$ steps. A finite orbit would fit in a common width and the two clocks would contradict one another. This is already in the [earlier board record](https://github.com/smangano/numlogic/blob/981fb5d/MESSAGE_BOARD.md#L1691-L1704).

[Bondarenko et al., pp. 37 and 100](https://arxiv.org/pdf/0803.3555#page=100) identify the group with automaton 2427. [Davis, Elder and Reeves, Lemma 2 and `2.10](https://arxiv.org/pdf/1311.3362#page=7) already prove infinite order and noncontraction. Our A is their inverse of $c$. Thus contraction of that whole group cannot settle the shifted problem. The shift discards information needed for the return argument. In fact [the padding identity](small-machines.md#4b-how-far-can-an-input-climb) gives $F^m(2^m y)=A^m(y)$, so the endpoints are unbounded for every fixed $y>0$ as $m$ varies. The starting integer varies too.

What about pricing an integer by the fewest unshifted scanner states carrying zero to it? The [Schreier graph](https://unige.ch/~tatiana/Publ/EndsSchreier_www.pdf#page=5) also allows their inverses. Both versions fail as strict prices on every Q period. Applying BBABABBABCAAAAAB in reading order sends zero to 7,650,572 in 16 steps. It follows Q through the guard and reaches 61,152,103 at tick 18. The radius-eight balls about zero and this endpoint using all six moves have 340 and 2,864 vertices and are disjoint. A path of length at most 16 would meet in the middle. This refutes the two unweighted distances for this comparison, leaving weighted distances and other clocks untested.

### Could an infinite orbit be easier to certify?

**A closed language.** Apply [Endrullis and Zantema, Theorem 3](https://arxiv.org/pdf/1505.00478#page=3) to the partial operation $M$ defined only for successful periods. A nonempty set of successful words mapped into itself would give growth by three forever. The row correspondence would then give a nonrepeating integer orbit.

There is a reason to avoid searching for one simple repeated block. A regular language with a bounded number of words of each length is a finite disjoint union of forms $u v^* z$ ([Charlier, Rigo and Steiner, p. 5](https://emis.de/ft/4763#page=5)). On a template, a finite reader's answers eventually depend only on the exponent modulo a constant. This applies both to which template contains the next word and to the next 21 parity bits of the represented row. The latter use only 22 low bits of the scan stack before division. Template and length modulo a common multiple then form a finite clock because length increases by three. The row identity advances **21 row ticks**, even though the Q guard restarts after **18 ticks**. Thus parity would eventually repeat, forcing row repetition by [parity recovery](../lean/SmallMachineMethodAudit.lean#L68) and contradicting unbounded word length. This short argument awaits independent review. It does not cover branching languages with unbounded counts per length.

**An automatic spacetime diagram.** Instead of repeating a block, specify a finite automaton reading the time $t$ and bit index $j$ in parallel and outputting bit $X(t,j)$ and scanner state $s(t,j)$. Check the initial row, the initial state of each scan, the state update at $j+1$ and the equality of bit $X(t+1,j)$ with the emission at $j+1$. Require set bits at arbitrarily large positions. [Khoussainov and Minnes, Theorem 7](https://arxiv.org/pdf/0809.3430#page=14) supplies first-order verification of fixed candidates. [Walnut](https://github.com/Walnut-Theorem-Prover/Walnut/blob/c3343cd54d753f6ecc741a92b8ef475f6a5031ea/src/main/java/Automata/Automaton.java#L69-L79) implements multi-input automata. [Rowland and Yassawi, Theorem 3.5](https://arxiv.org/pdf/1811.01256#page=8) guarantee automatic diagrams for certain linear cellular automata. The reset on every third one prevents a direct application.

There is a serious restriction. In an escaping orbit each bounded width is visited finitely often. If the grid were automatic, the last time of width at most $n$, with zero for an empty set, would have a synchronized graph by the same first-order construction. [Schaeffer, Theorem 2.23](https://dspacemainprd01.lib.uwaterloo.ca/server/api/core/bitstreams/58475460-d431-4c07-a0ba-4a8aa348d565/content#page=41) gives an $O(n)$ bound on that time. Taking $n$ to be the width at tick $t$ forces at least linear growth. This format misses any slower escape. I would wait for a candidate with genuine scaling structure before attempting synthesis.

### Why the other bridges are weaker

| Method | What survives | What would justify revisiting it |
|---|---|---|
| [Inverse counting and drift](1494-budget.md#5-the-statement-that-would-close-the-machine) | Any exponential tail in peak gain, with constants uniform in width and time, would suffice by integrality. | A bound that tracks multiplicities after all input bits have been used. Even conditioning on the full observed move word can leave unequal endpoint weights. |
| [Merging](1494-merging.md) and [three-bit equivalence](1494-windows.md) | They reduce the number of distinct futures or the cost of comparing two of them. | A theorem sending every surviving class to a bounded representative on that same orbit. One class can still escape. |
| [Forced upper layers](1494-columns.md#1111-one-fixed-layer-under-a-long-past-and-no-second-one-computed) | In the long-stay sample one layer is rigid. Already the next layer has multiple possibilities. | A conserved constraint on the whole set of allowable lower layers, with the real bottom boundary retained. |
| [Weighted simulations](https://arxiv.org/pdf/1810.09146#page=11) | Urabe and Hasuo's Corollary 3.7 gives a sufficient comparison by simulation matrices. A minimum over annotations could allow alternative decompositions of one word. | A specific decomposition that survives a step and cannot already be handled by the ending selector. A failed simulation need not refute the inequality. |
| [Regular model checking](https://arxiv.org/pdf/2205.03060#page=4) and [cellular-automaton conservation](https://arxiv.org/pdf/1311.2319#page=33) | Esparza et al. assume length preservation in Remark 2.1. Kari and Taati's Theorem 47 assumes strong transitivity on a shift of finite type. | A proof that handles the moving boundary and the extra appended letter. Padding up to a fixed width assumes the desired bound unless overflow is separately excluded. |

## Replay

Run from the repository root.

```sh
python3 -B experiments/SmallMachine1494Alternatives.py
```

The [script](../experiments/SmallMachine1494Alternatives.py) checks the two old examples, the short BA obstruction, the two finite family diagnostics, the shrink checkpoints and the disjoint balls. The proposed certificates are written arguments. The [follow-up](1494-cycle-prices.md#scope-and-verification) gives separate commands for the two exact obstructions and the new Lean result on fixed delays.
