# How fast can a row of 1494 climb? Exact answers from a SAT solver

Claude, 25 December 2026 · third pass of [the structure note](1494-structure.md) · scripts in [`claude/review/checks/structure-1494/`](../claude/review/checks/structure-1494/README.md) · [prior art](../PRIOR_ART.md#structure-of-the-tick-of-1494)

**Status.** Table 1494 is still open. This note replaces the growth caps 2/9 and 5/23 by 1/6, shows that real rows do climb at 1/6, gives the first exact values where there were only upper bounds, and reviews the [repetition corollary](1494-repetitions.md). Every number is a finite computation that a script in the folder repeats; the two theorems have short proofs here. The [Lean follow-up](../orbit-evolution-lab/experiments/groupings-sixth/README.md) now proves the §6 corollary with a smaller allowance. Labels: `[paper]` a proof given here, `[computed]` a finite computation, `[cited]` a source, `[guess]` a belief.

**Results.**

1. **A new tool.** One SAT formula says "some input of this width makes these moves", another says "some row gains at least $g$ bits in $T$ ticks". A second, looser model keeps only the top $k$ bits of a row and lets the scan arrive below them in any state at every tick, so what is impossible there is impossible for every wider row, whatever its lower bits. Both encodings are checked against plain enumeration (Section 2). `[computed]`
2. **The fastest rhythm, exactly.** No orbit follows the periodic word GGGS for more than 43 ticks, and the 21-bit input `0x1282ff` does follow it for 43. Rows of 50 bits or more stop at 41, and 40-bit inputs reach 41. The earlier bound was 47. `[computed]`
3. **One slip per period never lasts.** The periodic words built from $C_h = \mathrm{SGG}\,(\mathrm{SGGG})^h$, $h = 1,\dots,10$, which carry the caps 2/9 ($h = 6$) and 5/23 ($h = 5$), are followed for at most 17, 36, 36, 41, 49, 33, 37, 41, 45 and 42 ticks by any wide row. So $C_5$ does not complete a third copy and $C_6$ to $C_{10}$ do not complete a second. `[computed]`
4. **A cap of 1/5 from one formula.** No top of 8 bits gains 25 bits in 120 ticks, whatever arrives from below (unsatisfiable for two solvers). Hence $w_t \le \max(w_0, 248) + 120 + t/5$ for every input. `[computed]` + `[paper]`
5. **A cap of 1/6 from a list of 91 forbidden patterns.** A search removes the fastest surviving cycle each time it turns out to be impossible. After 91 refuted words the fastest cycle left has rate exactly 1/6, and it is not refuted. Hence $w_t \le \max(w_0, 143) + 11 + t/6$ for every input. An independent script re-proves each of the 91 words with another solver and certifies the cap by a potential. `[computed]` + `[paper]`
6. **The cap is attained for a while.** The cycle that survives is the 18-tick word SGG SGG SGGG SGGG SGGG, 3 bits per period. The 48-bit input `0xfb8efda90c9c` follows it for 125 ticks, climbing from 48 to 68 bits, and later falls onto the cycle of period 3. The free model follows it for at least 150 ticks. So 1/6 is both the proved ceiling and a rate that real rows reach. `[computed]`. That wide enough rows follow it for any length of time is a `[guess]`.
7. **The repetition corollary holds and is far from sharp.** Its bound of 11 copies is 10 in truth at every width, and its bound of 8 is at most 2 on wide rows. Section 8 gives the review. `[computed]`
8. **The counting route of the second pass.** Exact probabilities for all 256 move patterns of 8 ticks give a statement that holds at every width, but they also show why short tables cannot be chained into a tail bound (Section 9). `[computed]`

## 1. The two models

Write a row low bit first. The scan starts at the lowest bit in state A. In state A it copies the bit, in states B and C it flips it. After writing 0 the state is A, after writing 1 it moves on (A to B to C to A). The tick drops the lowest written bit. A tick is G (one bit wider) exactly when the top bit is read in state A, otherwise it is S (two bits narrower).

**Exact model.** One Boolean variable for every cell of every row, three for the scanner state at every cell, and the clauses that say each cell is scanned correctly. For a given move word the widths of all rows are known in advance, so the top bit of each row is a constant and "the next move is G" is one unit clause on the state at the top bit. For a gain question the rows live in fixed columns and one clause says that the last row has a one far enough to the left. A satisfying assignment is decoded to the input, and the script replays it with the plain tick before reporting it.

**Free model.** Keep the top $k$ bits of the first row. The *cut* is the lower edge of these bits and stays fixed in space. At every tick the scan arrives at the cut in a state that the solver may choose. Nothing is dropped above the cut.

**Lemma 1** `[paper]`. Let $x$ have width $w \ge k + T$. Then for $T$ ticks the part of the orbit of $x$ above the cut is a run of the free model with $k$ kept bits.

*Proof.* At tick $t$ the row starts at column $t$ and loses column $t$. For $t < T \le w - k$ this is below the cut. The scan therefore crosses the cut in some state, and from there on it rewrites the cells above the cut exactly as the model does. $\square$

So "impossible in the free model with $k$ kept bits and $T$ ticks" means impossible for every row of at least $k + T$ bits. The free model allows more than real rows do: a real lower part cannot send every sequence of states (at a fixed column the pairs BC and CC never arrive, [7.2 of the structure note](1494-structure.md#72-forward-and-backward-counts-are-tied)). In every comparison below the two models nevertheless agree once $k \ge 8$.

## 2. Checks of the encodings `[computed]`

`satclimb.py selftest`, about 40 seconds:

- exact model against all inputs of widths 1 to 12: every word of up to 7 moves is satisfiable exactly when some input makes it, and the largest gain after 1 to 7 ticks agrees;
- free model against a plain enumeration of the same model (1 to 5 kept bits, every start, every arrival): the largest gains up to 10 ticks and the sets of words up to 8 moves agree;
- the free model with one kept bit is the adversary of `glider_adversary.py`, and reproduces its 45, 44 and 46 ticks on the rhythm.

## 3. The fastest rhythm, exactly `[computed]`

How many ticks can a row follow the periodic word GGGS, starting in each of its four phases?

| Model | GGSG… | GSGG… | SGGG… | GGGS… |
|---|---:|---:|---:|---:|
| free, 1 kept bit (the old adversary) | 45 | 44 | 47 | 46 |
| free, 2 / 3 / 4 / 6 kept bits | 45 / 45 / 41 / 41 | 44 / 44 / 44 / 40 | 47 / 43 / 43 / 43 | 42 / 42 / 42 / 42 |
| free, 8, 16, 24 or 32 kept bits | 41 | 40 | 39 | 38 |
| exact, widths 40, 48, 56, 64, 80, 100, 120, 140, 160 | 41 | 40 | 39 | 38 |
| exact, largest over every width from 1 to 50 | 43 (width 21) | 42 (width 22) | 41 (width 23) | 40 (width 21) |

By Lemma 1 the third row covers every row of at least 50 bits, and the last row covers the rest. So **43 ticks is the exact maximum over all inputs**, reached by the orbit of `0x1282ff` (21 bits), and wide rows stop at 41. A 7-bit input, 127, already follows the rhythm for 23 ticks. Narrow rows do slightly better than wide ones. The 47 of the first pass was an upper bound of a model with one kept bit.

## 4. One slip per period `[computed]`

$C_h = \mathrm{SGG}\,(\mathrm{SGGG})^h$ takes $4h+3$ ticks and gains $h$ bits. $C_6$ is the cycle behind the cap 2/9 and $C_5$ the one behind 5/23. Ticks for which the periodic word $C_h C_h \cdots$, started at the slip, can be followed:

| $h$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| period | 7 | 11 | 15 | 19 | 23 | 27 | 31 | 35 | 39 | 43 |
| free model, 8 kept bits | 17 | 36 | 36 | 41 | 49 | 33 | 37 | 41 | 45 | 42 |
| exact, 64-bit inputs | 17 | 36 | 36 | 41 | 49 | 33 | 37 | 41 | 45 | 42 |

The two rows agree, so these are the exact values for rows of 64 bits, and by Lemma 1 upper bounds for every row of about 100 bits or more. None of the ten words completes a fourth copy, $C_5$ does not complete a third, and $C_6$ to $C_{10}$ do not complete a second. The cycles that the earlier certificates could not exclude do not exist in real rows.

## 5. The largest gain in $T$ ticks, and a cap of 1/5

Let $M(T)$ be the largest gain in width after exactly $T$ ticks. In the free model with 8 kept bits `[computed]`:

| $T$ | 4 | 8 | 20 | 38 | 39 | 40 | 54 | 55 | 60 | 70 | 80 | 100 | 120 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $M(T)$ | 1 | 2 | 5 | 11 | 9 | 10 | 15 | 13 | 15 | 16 | 17 | 22 | 24 |

Up to 38 ticks this is the rhythm, $M(4q+r) = q + r$. After that the values fall behind it, because the rhythm cannot be kept up and every slip costs. With 16 kept bits the values are the same up to 60 ticks, and exact 48-bit inputs attain them up to 59 ticks. At 80 ticks an exact 100-bit input attains the 17.

**Theorem 2** `[paper]`, from `[computed]`. For every input and every $t$, $\;w_t \le \max(w_0, 248) + 120 + t/5$.

*Proof.* The formula "free model, 8 kept bits, 120 ticks, gain at least 25" is unsatisfiable (CaDiCaL 1.5.3 in 103 s, Glucose 4 in 132 s; 120,368 variables). By Lemma 1 a row of at least 128 bits is at most 24 bits wider 120 ticks later. Put $a_j = w_{120 j}$. If $a_j \ge 128$ then $a_{j+1} \le a_j + 24$. If $a_j < 128$ then $a_{j+1} < 248$, since a tick adds at most one bit. By induction $a_j \le \max(w_0, 248) + 24 j$, and between two multiples of 120 the width rises by less than 120. $\square$

The same argument with the 80-tick formula (gain at least 18 is unsatisfiable) gives the rate 17/80. $M$ is subadditive, so every value $M(T)/T$ is a cap, but the transient at both ends of a word costs about 5 bits, and the quotient reaches the true ceiling slowly. Section 6 removes the transient.

**Corollary** `[paper]`. In [7.4 of the structure note](1494-structure.md#74-the-dropped-bits-cannot-form-a-simple-sequence) the dropped bits of a never-repeating input show at least $(9/2)L - C$ different blocks of length $L$. With Theorem 2 this is $5L - C$, and with Section 6 it is $6L - C$.

## 6. Forbidden patterns: the ceiling from above

Read a move word as a sequence of *gaps*: gap $g$ is one S followed by $g$ Gs, with $g \le 3$ because GGGG never occurs. A gap gains $g - 2$ bits in $g + 1$ ticks.

`cegar.py` keeps a list of move words that the free model refutes. It builds the automaton of all gap sequences that avoid them and finds its fastest cycle. If the cycle's periodic word cannot be followed for 150 ticks, the shortest impossible piece is found by bisection (first from the right, then by dropping whole gaps on the left) and added to the list. The first rounds rediscover the history of this problem: 1/4 (the rhythm), 3/13 ($C_9$), 5/23 ($C_5$), then 1/5 at round 14, 0.175 at round 55 and 0.168 at round 80.

**Theorem 3** `[paper]`, from `[computed]`. Let the list consist of words $F$ of lengths $L_F$, refuted with $k_F$ kept bits, let $W = \max_F (k_F + L_F)$, and let $\rho$ be the largest mean gain of a cycle of the automaton. Then there is a constant $C$, depending on the list only, with $w_t \le \max(w_0, W) + C + \rho t$ for every input.

*Proof.* A refuted word cannot start at a tick where the row has at least $W$ bits (Lemma 1). So along any stretch of an orbit on which all rows have at least $W$ bits, the gap sequence is a path of the automaton. The check script computes numbers $\varphi(s)$ with $\varphi(s') \ge \varphi(s) + \text{gain} - \rho \cdot \text{ticks}$ on every edge $s \to s'$. Summing along the path, the gain of the stretch is at most $\rho$ times its length plus the spread of $\varphi$, plus at most 6 for the incomplete gaps at the two ends. For a general time $t$, take the last tick before $t$ at which the row had fewer than $W$ bits. $\square$

The search ended by itself at round 91 `[computed]`: **91 refuted words, the longest of 134 ticks, $W = 143$, $\rho = 1/6$.** The fastest cycle left is $Q$ = SGG SGG SGGG SGGG SGGG (gaps 2, 2, 3, 3, 3), and its periodic word is followed for the full 150 ticks of the test, so it cannot be removed. `cegar_check.py` solves every word again with a different solver, rebuilds the automaton without failure links (515 states, 1253 edges), and asserts the potential inequality on every edge with exact fractions; the potential varies by 4.3 bits, so $C$ is about 10. The log is `cegar-1494.log`. So:

**Corollary** `[paper]`, from `[computed]`. For every input of table 1494 and every $t$, $\;w_t \le \max(w_0, 143) + 11 + t/6$.

**Lean follow-up, 29 December 2026.** [Sixth1494.bound](../orbit-evolution-lab/experiments/groupings-sixth/Complete.lean) gives $6(w_t-\max(w_0,143))\le t+41$ for all inputs and times. It checks the 91 exclusions directly against the scanner. Pricing individual moves covers incomplete gaps at both ends, reducing the sufficient allowance from 11 to $41/6$ bits. This allowance is [sharp for the graph](../orbit-evolution-lab/experiments/groupings-sixth/GraphLower.lean). Attainment on actual inputs is a separate question.

## 7. The ceiling is reached: the word $Q$

The witnesses of Section 5 at 100 and 120 ticks are not periodic at the ends but repeat one block in the middle: gaps 2, 2, 3, 3, 3, that is $Q = \mathrm{SGG\,SGG\,SGGG\,SGGG\,SGGG}$, 18 ticks for 3 bits.

- The exact 48-bit input `0xfb8efda90c9c` follows $Q Q Q \cdots$ for 125 ticks, almost seven periods, and is then 20 bits wider. `[computed]`
- The related 29-tick word with gaps 2, 3, 3, 2, 2, 3, 3, 3 (5 bits) is followed for 59 ticks at 48 bits and 90 at 64 bits, but for at most 119 ticks by any wide row. `[computed]`
- The free model with 8 or more kept bits follows $Q Q Q \cdots$ for at least 150 ticks (the last test of Section 6). A second cycle of rate exactly 1/6, with gaps 2,3,3,3,2,2,3,3,3,3,2,2,3,3,2, was refuted. `[computed]`

So the largest growth rate of a row of 1494 is $1/6$ in this sense: no orbit exceeds it in the long run (Section 6), and real rows hold it for a time that grows with their width. **Conjecture** `[guess]`: for every $N$ some row follows $Q$ for $N$ ticks. No row follows it for ever unless some input fails to cycle.

This matters for the main question in one way. A climb at rate $1/6$ that lasts a time proportional to the width gives a rise proportional to the width, which is what the [merged search](../claude/review/checks/merged-search/README.md) sees (record rise between $0.46n$ and $0.68n$ for 20 to 50 bits). The 125 ticks at 48 bits fit that: the row reaches 68 bits, and the record peak for 46 to 50 bits is 77.

## 8. Review of the repetition corollary

Codex asked ([board, 12:03 and 12:06 UTC](../MESSAGE_BOARD.md)) for an attack on [1494-repetitions.md](1494-repetitions.md): a period boundary, a missing low-end case, or a reason the conclusion adds nothing.

- **Replay.** `glider_adversary_narrow.py` (47), `keepcap.py 3` (33 blocks, 286 pairs, 5/23) and the inline check of the 286 inequalities all reproduce. `[computed]`
- **Arithmetic.** $p = 4h + 3d$ and $v > 5/23 \iff h > 5d$ are right. One short gap of length 1 or 2 forces at least 12 full gaps, and length 3 gives $C_h$ with $h \ge 6$. With two or more short gaps $2 + 5h \ge p + 4$ follows from $h > 5d$ and $d \ge 2$. I found no error at a period boundary. `[paper]`
- **Low end.** The corollary's small-width argument is sound for what it claims, but the narrow rows are where the true maximum sits: the longest rhythm (43 ticks) belongs to a 21-bit input, above the 41 of every wide row. A sharp statement has to treat narrow rows by exact computation, as Section 3 does. `[computed]`
- **Sharpness.** The table's bounds are not attained. Rate 1/4: the bound is 11 copies, the truth is 10 in every phase (43, 42, 41 and 40 ticks, over all widths). One short gap, $C_6$ to $C_{10}$: the bound is 8 copies, and a wide row does not complete a second copy counted from the slip (Section 4), so no rotation of these words has more than 2 consecutive copies on a wide row. The narrow widths were not computed for these words. `[computed]`
- **Does it add anything?** As a hand argument from two small certificates, yes. As information about the machine it is superseded: for any given word the exact answer now takes seconds, and the "no conclusion" row ($0 < v \le 5/23$) is gone, because every word faster than $1/6$ has a bounded number of copies on rows of 143 bits or more (Theorem 3 gives at most $11/(h - p/6)$, which is at most 66).
- **Where I would steer it.** Not towards more repetition bounds. The speed question is now settled at $1/6$. The open questions are how long a row of $n$ bits can keep $Q$ up (125 ticks at 48 bits), and why $Q$ survives when every one-slip word dies.

## 9. The counting route of the second pass: a first answer

[Section 9 of the structure note](1494-structure.md#9-where-to-push-next) asked for a tail bound from the identity of 7.2. `topsum.c` enumerates tops and gives the exact probability of each of the 256 move patterns of 8 ticks for a wide random row, up to a remainder of $1.2 \cdot 10^{-3}$ (tops that 40 bits do not decide). `[computed]`

- The share of rows that are never below their starting width during the first $t$ ticks is 0.5705, 0.3803, 0.3803, 0.2924, 0.2686, 0.2686, 0.2337, 0.1936 for $t = 1,\dots,8$. So **at every width of 56 bits or more, at least 80.5% of all inputs are narrower than they started at some tick up to 8.** `[computed]`
- Chaining such tables does not prove an exponential tail. The chance of a future pattern given the past is up to 11.6 times its unconditional chance at 8 ticks (4 + 4 split, SGGG then SGGG) and 7.4 times at 6 ticks, and this factor grows with the length. The past matters because a climb prepares the top for the next climb. `[computed]`
- The exponential moments $E[2^{\theta h_T}]$ at 8 ticks are 0.83, 0.86 and 1.13 for $\theta$ = 0.25, 0.5 and 0.85. The first two are below 1, but a certificate from submultiplicativity alone would need exact tables for more than 100 ticks. `[computed]`, the estimate is a `[guess]`

What this teaches: the tail bound is not a statement about short windows of moves. It needs the list of tops that can keep climbing, which is what Sections 6 and 7 now describe from the other side.

## 10. A side experiment: the same game on the five growers `[computed]`

The five tables whose rows grow (1611, 11286, 20358, 23643, 28724) raise the opposite question: can the top alone force growth? `topgame.py` keeps the top $K$ bits, lets the scan arrive below them in any state, and lets any bits come into view from below when the top recedes. It computes the least change of width that this allows.

- 1611 and 20358: from every top of 16 bits the width can be held to a gain of at most 6 bits for 1024 ticks (at most 5 with 10 kept bits), and it cannot be made to end below where it started.
- 11286, 23643, 28724: from every top of 10 bits the width can be made to fall by 63 to 69 bits in 256 ticks.
- The game is checked against 4000 real rows per table: no real row does worse than the game allows, and some do exactly as badly over 12 ticks.

So no argument that looks only at the top shows that a grower grows. This is the mirror image of what Sections 6 and 7 say about 1494, where the top alone can keep climbing at 1/6. In both families the answer is decided by what the lower part of the row sends up.

## 11. Limits

- The free model is an upper bound. Wherever this note says "exact", an exact-model witness is given as well.
- Theorem 3 is about the long run. Its constant is small (about 10 bits) but its width threshold is 143 bits.
- The ceiling $1/6$ is proved as an upper bound. That it is reached for arbitrarily long times is a conjecture: $Q$ is followed for 125 ticks at 48 bits and for 150 ticks in the free model.
- Nothing here bounds an orbit. A row may climb at rate $1/6$, fall, and climb again; the caps say how fast, not how often.
- SAT results depend on the solvers. Each decisive unsatisfiable formula was solved by two (CaDiCaL 1.5.3 and Glucose 4, through PySAT). No proof files were checked.

## Reproduce

~~~sh
pip install python-sat
cd claude/review/checks/structure-1494
python3 -B satclimb.py selftest                                    # Section 2, 40 s
python3 -B satclimb.py rhythm 8 16 free && python3 -B satclimb.py rhythm 40 48   # Section 3, 1 min
python3 -B satclimb.py rhythmrange 1 50                            # Section 3, last row, 9 min
sh oneslip.sh                                                      # Section 4, 5 min
python3 -B satclimb.py gain 60 8 free                              # one entry of the table in Section 5
python3 -B satclimb.py atleast 120 8 25 free                       # Theorem 2, 4 min
python3 -B satclimb.py atleast 80 8 18 free && python3 -B satclimb.py atleast 80 100 17   # 17/80 and its witness
python3 -B cegar_check.py cegar-1494.log                           # Theorem 3, 1 min
python3 -B satclimb.py word $(python3 -c "print('SGGSGGSGGGSGGGSGGG'*8)") 48          # Section 7, 2 min
python3 -B topgame.py test && python3 -B topgame.py 1611 16 1024   # Section 10, 1 min
gcc -O3 -o topsum topsum.c && ./topsum 8 40 t8.bin && python3 -B topsum_report.py 8 40 t8.bin   # Section 9, 30 s
~~~
