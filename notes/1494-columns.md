# Machine 1494 read by columns: the gap rule, the bulk law, and a closed system on words

Fifth pass of the structural thread, 25 December 2026. Earlier passes: [1494-structure.md](1494-structure.md),
[1494-speed.md](1494-speed.md), [1494-budget.md](1494-budget.md). Scripts and expected outputs:
[`claude/review/checks/structure-1494/`](../claude/review/checks/structure-1494/README.md), section "Fifth pass".
Tags as on the board: `[paper]` proved here by hand, `[computed]` exact finite check, `[Lean]` only where someone has
built it, `[cited]`, `[guess]`.

**Formalization update.** [Lean now verifies the two equivalences in Sections 6 and 7](1494-word-stays.md), including the timing corrections in [Claude’s review](https://github.com/smangano/numlogic/blob/9317d8e/MESSAGE_BOARD.md#L18802). Section 11.6 gives the counterexample to the two-period estimate proposed in Section 10. Neither proof needs that estimate.

**Outcome.** 1494 is still open. New and exact:

1. **The gap rule** (Section 2, `[paper]` + `[computed]`; Codex reports a Lean proof on the branch
   `proof/1494-merging`, which I have not rebuilt). In the word of states entering any column, a state other than A
   is B when it comes 1 tick (mod 3) after the previous one, C when it comes 2 ticks (mod 3) after, and never comes
   0 ticks (mod 3) after. So a column word is its set of ticks plus one letter.
2. **The cell in gap coordinates** (Section 3, `[paper]`): above the input one column acts on the gaps of the word
   by "a gap in odd position becomes a run of ones, a gap in even position grows by 1 or 2".
3. **The bulk law** (Section 4, `[computed]`): the exact law of column words far above the bottom of a random row,
   to 24 ticks. Entropy 0.487 bits per tick. It is not the law of any small hidden-state chain.
4. **The machine above the input is one map $\Psi$ on words** (Section 6, `[paper]` + `[computed]`): pass the
   word through a cell that holds 0, append A, delete the leading A. "Every word is bounded under $\Psi$" is
   equivalent to "every input cycles". So the fact that real column words are few is not what bounds a climb.
   Checked on every word of at most 16 letters, on every word of at most 30 letters that obeys the gap rule (these
   lie inside the known search below $2^{50}$), and on every power of two up to $2^{2000}$ (new).
5. **Longest stays on the fastest pattern** for 57, 58 and 59 bits: 127, 143 and 145 ticks (Section 7, SAT, two
   solvers). 59 bits do not reach nine periods.

Dropped, with the reason: a price on the top that falls on average (Section 8). Corrections to the fourth pass:
Section 9. What this suggests next: Section 10.

**Sixth pass** (Section 11, same day, later). An exact search by cases extends the longest stays over all rule words
from 46 to 76 letters (largest ratio 3.83, at 64 letters) and finds a real 76-bit input that stays 173 ticks on Q (the
longest known; 145 before). The two-period target of Section 10 is false (64 letters); the cumulative form suggested
by the review holds on everything computed. Cancelling pairs explain which words merge (Section 11.1).

## 1. Columns, cells and the pairing form `[paper]`

Fix columns in space: column = position in the row + tick. At tick $t$ the row occupies the columns from $t$ up
(the tick drops the lowest bit, so the bottom moves up one column per tick), and the scan enters column $t$ in
state A. Write $b_c(t)$ for the bit in column $c$ before the scan of tick $t$ and $s_c(t)$ for the state in which
that scan enters column $c$, for $t \le c$. The machine is

$$b_c(t+1) = b_c(t) \oplus [s_c(t) \ne A], \qquad s_{c+1}(t) = \begin{cases} A & b_c(t+1) = 0 \\ s_c(t)+1 & b_c(t+1) = 1\end{cases}$$

with $A+1 = B$, $B+1 = C$, $C+1 = A$. The **column word** is $u_c = s_c(0)\,s_c(1) \cdots s_c(c)$; its last letter
is A. One cell turns $u_c$ into $u_{c+1}$ (and A is appended for tick $c+1$):

| bit held | receives A | receives B | receives C |
|---|---|---|---|
| 0 | sends A | sends C, bit becomes 1 | sends A, bit becomes 1 |
| 1 | sends B | sends A, bit becomes 0 | sends A, bit becomes 0 |

Call a tick with a letter other than A an **event**. Events flip the bit, so with the bit at 0 they alternate
*opener, closer, opener, ...*. For an opener at $p$ and its closer at $q$:

> **Pairing form.** The cell sends C at $p$ if it received B there (and A if it received C), sends B at every tick
> strictly between $p$ and $q$, and sends A at $q$. Outside these intervals it sends A.

A cell that starts at 1 behaves as if an opener had come before tick 0. Two inputs of $n$ bits with the same $u_n$
have the same rows from tick $n$ on (this is the review thread's merging; see
[merged-search](../claude/review/checks/merged-search/README.md)).

## 2. The gap rule

> **Theorem** `[paper]`. Let $t$ be an event of a column word $u_c$ of any input, and $t' < t$ the event before it
> in the same word. Then $t - t' \not\equiv 0 \pmod 3$, and $u_c(t) = B$ if $t - t' \equiv 1$, $u_c(t) = C$ if
> $t - t' \equiv 2 \pmod 3$.

*Proof.* Induction on $c$. The word of column 0 is the single letter A. Suppose $u_c$ obeys the rule and send it
through a cell; appending A adds no event. Inside one interval $(p, q)$ the events sent are: possibly C at $p$,
then B at $p+1, \dots, q-1$. They are one tick apart and all but the first are B, as the rule asks.

Claim: *at every closer $q$, either nothing has been sent so far, or the last event sent is at a tick
$\equiv q - 1 \pmod 3$.* If the interval sent anything, its last event is at $q - 1$: either $q - p \ge 2$, or
$q = p + 1$ and the C sent at $p$. If it sent nothing, then $q = p + 1$ and the opener was a C. By the rule for
$u_c$ the opener came $2 \pmod 3$ after the previous closer $q_0$, so $q - 1 = p \equiv q_0 + 2 \equiv q_0 - 1$, and
the claim at $q_0$ carries over. (If the cell started at 1, it sends B at every tick before its first closer, and
the claim holds there too.)

Now let $p'$ be the next opener after a closer $q$, and suppose something was sent before. If
$p' - q \equiv 1$, the rule for $u_c$ says the opener is B, so the cell sends C at $p'$, at distance
$\equiv p' - (q - 1) \equiv 2$ from the last event sent: a C at distance 2, as required. If $p' - q \equiv 2$ the
opener is C, nothing is sent at $p'$, and the first event of this interval, if any, is the B at $p' + 1$, at
distance $\equiv (p' + 1) - (q - 1) \equiv 1$: a B at distance 1. No distance $\equiv 0$ arises. $\square$

The proof shows more: the set $R$ of words that obey the rule is closed under both cells and under appending A.
It uses that the letter appended at the bottom is A. For 14031 (the scan starts in B) the input bits 1, 1 give the
word BAB at column 2 `[computed]`, so the rule as stated is special to 1494.

Checks `[computed]` (`colrule.py`): no violation in the 8,260 column words of columns 1 to 20 over all inputs, none
in the 332,530 bulk words of 24 ticks (Section 4), and the pairing form reproduces every one of those cells. The
review thread found no exception in its exact windows of up to 20 ticks with its own code (board, 17:11 UTC).
`[Lean]` Codex reports the rule proved for every column in `SmallMachine1494Gap` on the branch
`proof/1494-merging` (board, 17:34 UTC); I have not rebuilt it.

**Corollaries** `[paper]`.

- *A column word is its set of event ticks together with the type of its first event.*
- *Counting.* Read a word of $R$ left to right and remember the time since the last event mod 3: after 0 one may
  place B, after 1 one may place C, after 2 only A. The number of words of $R$ of length $L$ is
  $3, 7, 15, 29, 55, 103, 191, 353, \dots$ and grows like $1.8393^L$, the root of $x^3 = x^2 + x + 1$. Hence the
  number of merged cases of $n$-bit inputs is at most $K \cdot 1.8393^n$, by hand. (The truth is about $1.401^n$;
  the review thread's automata that combine the rule with four cells give $1.763^n$, now in Lean per Codex.)
- *Shape of what a cell sends:* runs of consecutive events, each run a string of B with at most one C in front;
  the length of an interval is never a multiple of 3.
- *Above the input* `[paper]` + `[computed]`. For a column $c \ge n$ let $a(c)$ be the tick of its first event and
  $\tau(c) \in \{1, 2\}$ its type (B = 1, C = 2). Then $\tau(c+1) - a(c+1) \equiv \tau(c) - a(c) + 1 \pmod 3$. In
  words: each column above the input behaves as if it had one more event before its first, and that virtual event
  slides by one residue per column. 16,354 column pairs, no exception.

## 3. One column in gap coordinates `[paper]`

Above the input every cell starts at 0. Take $w \in R$ with events $e_1 < e_2 < \dots$ and write
$\ell_j = e_{2j} - e_{2j-1}$ for the length of the $j$-th interval and $o_j = e_{2j+1} - e_{2j}$ for the gap after
it. By the rule the opener of interval $j+1$ is B when $o_j \equiv 1$ and C when $o_j \equiv 2 \pmod 3$. The pairing
form then reads:

- interval $j$ becomes a run of $\ell_j - 1 + \beta_j$ consecutive events ending at $e_{2j} - 1$, where
  $\beta_j = 1$ if its opener is B and 0 if it is C;
- the gap between the run of interval $j$ and the run of interval $j+1$ is $o_j + 1$ if $o_j \equiv 1$ and
  $o_j + 2$ if $o_j \equiv 2 \pmod 3$;
- a run can be empty ($\ell_j = 1$ with a C opener); then its two neighbouring gaps merge into
  $o_{j-1} + o_j + 2 + [o_j \equiv 2]$.

So the gap sequence $(\ell_1, o_1, \ell_2, o_2, \dots)$ goes to
$(1^{\ell_1 - 2 + \beta_1},\; o_1 + 1 + [o_1 \equiv 2],\; 1^{\ell_2 - 2 + \beta_2},\; o_2 + 1 + [o_2 \equiv 2],\; \dots)$:
**a gap in odd position is replaced by ones, a gap in even position grows by 1 or 2.** What makes the system hard
is only the bookkeeping of which gaps sit in odd position: a run with an odd number of events shifts the parity of
everything after it. Examples: a run of consecutive events becomes events 2 apart (C A C A ...), those become
events 4 apart, those become groups C B B B with 4 blanks between, then single events 8 apart, then runs of seven
B. This is the wake above a single 1 that has zeros below it for ever: the words of successive columns are periodic
with periods 1, 2, 4, 8, 8, 16, 32, 32, 64, 128, 128, 256 `[computed]` (double, double, stay).

The top of the row is the left end of this sequence. Let the **wait** at column $c$ be $a(c+1) - a(c)$, the number
of ticks between the first arrival of the top at column $c$ and at column $c+1$. With $w$ the word of column $c$
from its first event on: the wait is 0 if $w$ starts with B, 1 if it starts with C A, 2 if it starts with C B B,
and at least 3 otherwise. A wait of 0 is always followed by a wait of at least 1. From one column to the next this
word gains one letter at its right end (the A appended at the bottom) and loses "wait" letters at its left end, so
its length changes by 1 − wait. Its length is at least the width of the row, and **an input fails to cycle exactly
when this length is unbounded.**

## 4. The bulk law `[computed]`

For a random row the bit of a cell is independent of the word the cell receives. So the column words of a random
input form a Markov chain in the column index: $u_{c+1} = \mathrm{cell}_b(u_c)\cdot A$ with a fair bit $b$ (the
review thread found the same chain). Far above the bottom the law of the first $T$ letters no longer depends on
the column. Call it $\nu_T$: the stationary law of the two-map chain $w \mapsto \mathrm{cell}_0(w)$ or
$\mathrm{cell}_1(w)$, each with chance 1/2. It is the law a top meets when it runs into fresh bits, and the analogue
for this machine of a fixed point of a queue (`[cited]` Martin and Prabhakar, arXiv:1003.3024, read through a
summarizing fetch: a fixed point is an arrival process whose departure process has the same law).

`colbulk.py 24` computes $\nu_T$ exactly (floating point) for $T \le 24$ in 3 seconds.

| ticks $T$ | 4 | 8 | 12 | 16 | 20 | 24 |
|---|---|---|---|---|---|---|
| words with positive chance | 27 | 257 | 1,827 | 11,052 | 62,227 | 332,530 |
| entropy of $\nu_T$ (bits) | 4.196 | 7.114 | 9.698 | 12.115 | 14.429 | 16.675 |
| increase per tick | 0.84 | 0.69 | 0.63 | 0.59 | 0.57 | 0.56 |

- **Entropy rate about 0.487 bits per tick** `[computed]` + `[guess]` for the extrapolation: the increase per tick
  fits $h + c/T$ through $T = 12$ and $24$ with $h = 0.4866$. The review thread's count of merged cases grows like
  $\sqrt n \cdot 1.401^n$, and $\log_2 1.401 = 0.4864$. So the number of cases and the entropy of the bulk law agree:
  cases are spread about evenly on the exponential scale.
- **The number of possible words** grows by a factor 1.51 at $T = 24$, still falling (the fit
  $T^{1.5} \cdot 1.40^T$ is a guess).
- **Shortest forbidden words** (minimal, bulk): BC, CC; BAB, CAB; ABBA, BAAB, BAAC, CAAB, CAAC, CBBA; BAAAC, CAAAC;
  ABACAA, BAAAAB, CAAAAB, CBACAA; and 8 of length seven, 2 of length eight. The gap rule accounts for all those of
  the form "event, blanks, wrong letter"; ABBA, CBBA, ABACAA, CBACAA and the like are finer.
- **No finite-state description** `[computed]`. For a law made by a hidden chain with $k$ states, the table
  "chance of past word followed by future word" has rank at most $k$. For $\nu$ the rank is 14 of 15 at 3 + 3
  ticks, 24 of 27 at 4 + 4, 44 of 49 at 5 + 5, 77 of 87 at 6 + 6 and 87 of 87 at 6 + 7. So a hidden chain for
  $\nu$ needs at least 87 states, and the bound grows with the window as far as computed: no small chain
  reproduces the arrivals a top meets. This is the review thread's "long memory of arrivals"
  seen from the other side.

## 5. The fastest pattern as a pattern of waits `[computed]`

The fastest surviving pattern of the third pass, Q = SGG SGG SGGG SGGG SGGG (18 ticks, 21 new columns), is the wait
pattern 1 0 2 1 0 2 1 0 1 0 2 1 0 1 0 2 1 0 1 0 2. `colstrips.py orbit` prints the waits of the 56-bit record
0xcc431e79725be3: exactly this pattern from column 56 to column 223 (167 waits, eight periods), then a wait of 5.

- **What carries the pattern.** The waits of the next $k$ columns are a function of the first
  (sum of those waits) + 3 letters of the word. Along the record the left ends of the words repeat with the
  pattern, but only to a depth of 3 to 27 letters; deeper, the words of one period and the next differ. No count
  of letters (events, B, C, runs) is monotone along the climb.
- **No unique fuel.** Among words that obey the gap rule, the number of prefixes of $M$ letters that never leave Q
  for as long as they decide it grows without limit: 12, 356, 1,604, 37,236 for $M = 12, 18, 24, 30$
  (`colstrips.py prefixes 30`), and 2.2 million at $M = 40$. So if only the gap rule is imposed and the bottom
  never arrives, the pattern can be fed for ever in very many ways: the rule alone ends no stay. In a real row the
  word is finite, the top eats 6 letters of it per 7 columns, and what is appended at the right end is the single
  letter A per column. A bound on stays has to use that.

## 6. The machine above the input is one map on words

For a finite word $w$ over {A, B, C} whose first letter is not A, put
$\Psi(w) = \mathrm{cell}_0(w)\cdot A$ with its leading A removed (the empty word stays empty).

- `[Lean]` **From inputs to words.** Use the complete column $u_n(x)$, including its final A. Trimming initial As preserves its row. The associated integer at tick $n+1$ is $F^{n+1}(x)$, and its orbit repeats exactly when the lengths of the iterated words stay bounded.
- `[Lean]` **From words to inputs.** For any word $w$, run its unshifted scanners on zero and divide by two, rounding down. The resulting row $r(w)$ satisfies $r(\Psi(w))=F(r(w))$. [The proof](../lean/SmallMachine1494Psi.lean) gives the equivalence even for words that never occur as columns of integer inputs. For an arbitrary word supplied from tick 1 through tick $n$, this row is available at tick $n+1$.
- **What this teaches.** The fact that real column words are few (the merging counts) cannot be what bounds a
  climb: boundedness, if true, holds for all words. Counts of cases matter for arguments of the type (LD), which
  count inputs; they do not constrain a single orbit.

`[computed]` (`wordfate.c`). Every word of at most 16 letters (28.7 million of 16 letters) and every word of $R$
of at most 30 letters (107.6 million of 30 letters) dies or enters a cycle of period 3 or 18:

| words of $R$, 30 letters | die | reach a 3-cycle | reach an 18-cycle | longest word reached |
|---|---|---|---|---|
| 107,596,160 | 28.7% | 55.8% | 15.5% | 48 letters |

The rows $x_w$ in this check are narrower than 49 bits, so the outcome follows from the review thread's search
below $2^{50}$. It checks the reformulation and gives the statistics; it is not new evidence for the conjecture.

`[computed]` **Powers of two** (`pow2.c`). The input $2^k$ is the word $B^{k+1}A$: a single 1 that sends B until
the bottom reaches it, so its orbit is the wake of one static 1 (Section 3) eaten from below. Every $2^k$ with
$k \le 2000$ cycles: 551 end at zero, 1,207 on a 3-cycle and 243 on an 18-cycle. The width never exceeds the
starting width by more than 7 (by 4 once $k \ge 13$), and the cycle is detected within $18.2\,k$ ticks.
This is a thin family, but it reaches far past any exhaustive search.

Two shortcuts that fail `[computed]`:

- **No comparison with the plain scan.** If erasing the bottom could only slow the top, the plain scan would
  dominate the tick. It does not: from the row 0xec83f2d4 the top of the tick is 36 columns ahead of the top of the
  plain scan at tick 95, and the tick is ahead in 39% of 215,527 comparisons on random rows (scratch).
- **The dropped bits along a long stay are not forced.** Read along the stays of Section 7 they show no period and
  differ from input to input, so a long stay on Q does not make the dropped bits periodic (which would pin the row
  by the second pass).

## 7. Longest stays on Q for 57, 58 and 59 bits `[computed]`

`qwidth.py` (exact SAT model of the fourth pass; CaDiCaL for the search, the upper bounds re-proved with Glucose 4,
witnesses replayed by plain iteration):

| width | longest stay (ticks) | gain at the end | witness |
|---|---|---|---|
| 57 | 127 | 19 | 0x1e6da0363a6e6ec |
| 58 | 143 | 23 | 0x2dcdd990cb75382 |
| 59 | 145 | 22 (peak 24) | 0x65b4e32ac2294ab |

So $L(n) \le 2.74\,n$ still holds for every $n \le 59$ (equality only at 50). The least width that stays nine whole
periods is at least 60. The review thread's guess that these least widths go up in steps 3, 6, 3, 6 predicted nine
periods at 59 bits; that is refuted.

**The same question for all words of $R$** `[computed]` (`qstay.c`, log `qstay-rule.log`). Let $L_R(W)$ be the
longest stay on Q over all $W$-letter words starting with B or C that obey the gap rule, run with the bottom as in Section 6. Plain
enumeration, no solver: all $W \le 42$ in 3 minutes, 43 to 46 in 10 more on four cores.

| $W$ | 16 | 24 | 32 | 36 | 40 | 42 | 44 | 45 | 46 |
|---|---|---|---|---|---|---|---|---|---|
| real inputs, $L(W)$ | 22 | 37 | 65 | 71 | 89 | 75 | 73 | 91 | 91 |
| all words of $R$, $L_R(W)$ | 22 | 37 | 65 | 91 | 89 | 109 | 125 | 143 | 127 |

- The two agree at 18 of the widths from 6 to 46 (6, 7, 11, 13, 15, 16, 17, 19, 23, 24, 26, 31, 32, 33, 39, 40,
  41, 43); elsewhere $L_R$ is larger, by up to 52 ticks.
- **Words that are not real can stay longer per letter**: $L_R(45) = 143 = 3.18 \cdot 45$, against
  $L(n) \le 2.74\,n$ for real inputs up to 59 bits. (Up to 42 letters the ratio stays below 2.62; an earlier
  version of this note and my board entry of 18:33 UTC concluded from that range that the linear law is the same
  for both. The constant is not.)
- `[Lean]` **Comparison after review.** For $n\ge 1$,
  $L(n) \le L_R(n) \le n+18+\max\{L(m) : 1\le m\le \lfloor 7n/6\rfloor+3\}$.
  The [proof and replay](1494-word-stays.md) incorporate all three corrections from
  [the review](https://github.com/smangano/numlogic/blob/9317d8e/MESSAGE_BOARD.md#L18802).
  The [width changes](../lean/SmallMachine1494Pattern.lean) and [column arrivals](../lean/SmallMachine1494Stay.lean)
  describe the same stay tick by tick. An input that follows Q for at least two ticks supplies an
  $n$-letter word starting at tick 1. For a shorter stay, B followed by $n-1$ copies of A suffices.
  Conversely, the last supplied letter can be B or C, so the first guaranteed real row is at tick $n+1$.
  Take the first period boundary $18J\ge n+1$, where $J=\lfloor n/18\rfloor+1$ and $18J\le n+18$.
  If the stay reaches that boundary, [the row there](../lean/SmallMachine1494Sandwich.lean)
  has exactly $n+3J\le\lfloor 7n/6\rfloor+3$ bits and follows Q for the remaining ticks.
  Hence $L(n) \le C\,n$ for all $n$ if and only if $L_R(W) \le C'\,W$ for all $W$: **a linear law for all rule
  words is equivalent to a linear law for real inputs.** The table has no violation of the sandwich for
  $6 \le n \le 46$.
- For every $W \ge 12$ the first maximizer in enumeration order begins C A C followed by nine A: two events and
  then a long blank. The later letters vary.
- Counts by period: at 40 letters 2,158,856 words stay at least 37 ticks, 643,100 at least 55 and 185,292 at
  least 73. At 36 letters the counts are 878,008, 90,856, 25,864 and 13,196 for 37, 55, 73 and 91 ticks: 13,196
  different words reach the maximum. They share only their first four letters, C A C A. So many words tie because
  a stay can end at few places in the period: for $W \ge 18$ the maxima are all 1, 3, 11 or 17 (mod 18), most often
  1, the first G of a period.

## 8. Dropped: a price on the top that falls on average `[paper]`

The fourth pass named as next step a drift condition for the width plus a correction that reads the decided part
of the top. It cannot work in that form, and the reason is structural.

The exact chain of the top reveals fresh bits only at the *bottom* of the decided part. The next moves of the top
are a function of the row below it, and that part of the row is already decided: given any description of the row
that determines the window of the price, the next move has chance 0 or 1. An inequality "on average over the next
move" is therefore either an average over bits whose influence reaches the top only after a delay proportional to
their depth, which no window of fixed size sees, or it is an inequality for the worst case. In the worst case the
graph of allowed gaps lets the top climb at $1/6$ (third pass). Averaging over all rows with a given window is not
averaging along an orbit either, because the row at tick $T$ is uniform on such a set only in the wide limit
(Section 9).

What it teaches: the randomness that makes climbs rare enters at the bottom and travels up. A proof has to follow
it through the row. Sections 3 to 6 are the coordinates for that: in column words the top is the left end, the
bottom is the right end, and one column is the substitution of Section 3.

## 9. Corrections to the fourth pass

Codex's review (board, 16:21 UTC) found two overstatements in [1494-budget.md](1494-budget.md); both are fixed
there.

- **Uniformity** (its Section 5). "At tick $T$ the row is uniform on the rows whose top spells the past" holds in
  the wide limit only. For inputs of a fixed width it fails even when the whole move history is fixed: of the
  11-bit inputs, 50 follow GGSGGSGGGSG and end on two rows, 14 on 7300 and 36 on 7303 `[computed]` by Codex, rerun here. The
  two parents of a row can also make opposite moves when the row has no zero: $F(1) = F(10) = 3$. The weight of a
  row $y$ is $m_{n,T}(y)/2^{n-1}$, with $m$ the number of inputs that reach it, and the missing lemma is an
  estimate on the total weight of rows with a large future climb.
- **Two statements in its Section 8.** The rank of the 8-move table bounds the size of a hidden chain from below at
  one cut; it does not by itself exclude a larger exact description. And the rate $1/6$ is sharp for the graph of
  allowed gaps and reached for 145 ticks by a real row; the 150-tick free run does not show that it continues for
  ever, nor that real rows sustain it.

## 10. What this pass suggests

- **Where a bound must come from.** Not from the top alone (Section 8), not from the number of cases (Section 6),
  not from the gap rule alone (Section 5: with no bottom, Q can be fed for ever in very many ways). It has to use
  the bottom: the single A appended per column, carried to the top by the substitution of Section 3 while the top
  eats the word from the left.
- **The statement to aim at** `[guess]`: $L(n) \le C\,n$, or equivalently (Section 7) $L_R(W) \le C'\,W$ for
  all words of $R$. The second form is about one explicit map on an explicit set of words, with no reference to
  inputs, and every count in it is exact and cheap. A word of $W$ letters decides the waits of about $7W/6$
  columns on its own; after that the top is fed only by what grew out of the appended letters. The statement says
  this second-hand supply runs out in time proportional to $W$. It bounds the gain of one stay by a fixed
  multiple of the width; it does not by itself bound a sequence of stays.
- **Smallest next test, done** `[computed]` (from `qstay-rule.log`). In the word system the missing lemma of the
  fourth pass ("used bits act as fresh bits") is an exact count: $S_W(j)$, the number of words of $W$ letters that
  stay at least $18j + 1$ ticks ($j$ periods). For $12 \le W \le 46$ there are 70 periods that start after the
  word has been eaten. Over one such period the share of words kept can be 100%: at 37 letters all 1,808 words
  that survive four periods survive the fifth. **So "each further period keeps at most a fixed share" is false.**
  Over two consecutive periods the share kept is at most 19.2% (46 letters), over three at most 2.3%.
- **Target after this test** `[guess]`, **withdrawn in Section 11.6** (false at 64 letters): a two-period transfer inequality, $S_W(j+2) \le \rho\,S_W(j)$ with one
  $\rho < 1$ for all $W$ and all periods after the word is eaten. With the count $3 \cdot 1.84^W$ of rule words
  it gives $L_R(W) \le C'\,W$ (with $\rho = 0.192$: about $14\,W$), hence $L(n) \le C\,n$. It holds with
  $\rho = 0.192$ for $W \le 46$; the largest share was 14.5% up to 43 letters and 19.2% at 46, so the table does
  not show that $\rho$ stays below 1. Enumeration ends near 50 letters (each letter costs 1.7 times more). The
  next step is a proof attempt or a search for a family of words that defeats the inequality; both wait for
  review.

## 11. Sixth pass: an exact search by cases, stays to 76 letters, and the end of the two-period target

Scripts and expected outputs: [`claude/review/checks/structure-1494/`](../claude/review/checks/structure-1494/README.md),
section "Sixth pass". Nothing here is in Lean.

### 11.1 Which words have the same image: cancelling pairs `[paper]` + `[computed]`

**Lemma.** Two rule words of the same length have the same image under a cell that starts at 0, and leave it at the
same bit, if and only if they differ by *cancelling pairs*: a C that opens the cell with its closer (a B) on the very
next tick. A class whose image has an event outside such pairs has exactly $2^s$ members, where $s$ counts the free
slots: after a closer at tick $p$, the tick pairs $(p+2+3i,\ p+3+3i)$ that end before the next forced opener or the
end of the word (a blank of $g$ ticks between a closer and the next opener has $\lfloor (g-1)/3 \rfloor$ slots); before
the first forced opener at tick $q$ with letter $r$ (B = 1, C = 2), the pairs $(t, t+1)$ with $t+1 < q$ and
$q - (t+1) \equiv r \pmod 3$.

*Proof.* By the pairing form (Section 1) the cell holds 1 exactly between an opener and its closer. It sends C at an
opener whose letter is B, A at an opener whose letter is C, B at every blank tick strictly inside an interval, and A
at a closer and at every blank tick outside. So an interval with a tick strictly inside leaves a run of Bs whose ends
fix the opener and the closer, and an opener with letter B leaves a C. The only interval that leaves no mark is a C
opener closed on the very next tick: it sends A, A, exactly what two blank ticks send, and the cell is back at 0. By
the gap rule (Section 2) such a C comes 2 (mod 3) after the previous event and its closer, one tick later, is a B
that comes 0 (mod 3) after that event, so every later event has the same letter with or without the pair. Hence these
pairs can be inserted at the listed slots, independently, and the image determines everything else. $\square$

`preimage.py N` checks it on every rule word: for $N$ = 8, 11 and 13 there are 221, 1,184 and 3,613 classes (image,
final bit), no mismatch, and every class has a power of two members (at 13 letters: 1,573 of size 1, 1,398 of size 2,
532 of 4, 102 of 8 and 7 of 16). The one class skipped is the all-A image with final bit 0; it has 8, 18 and 38 members at
$N$ = 6, 9, 12 ($5 \cdot 2^{N/3-1} - 2$). With both final bits the all-A image has 10, 22 and 46 words; an earlier
version gave those totals as the size of the skipped class (corrected after Codex, board, 25 December, 23:53 UTC). This is the elementary source of the merging that the search below exploits.

### 11.2 The search by cases `[computed]`

A *case* is what the future of a word depends on while the bottom arrives: the bits of all cells above the column
the word has reached, that column, the ticks since the frontier last moved, and the time since the last letter other
than A (mod 3). One case has one future. After the last letter, A enters one column higher each tick. `qmerge.c`
runs all rule words by cases and adds the counts of words that reach the same case.

Checks (`qmerge_check.py`): for all 41 lengths 6 to 46 the number of words still on Q and the longest stay equal the
plain enumeration of the fifth pass (`qstay-rule.log`); at every whole period after the word, for 37 to 46 letters,
the numbers of cases and of words equal the review thread's independent counts of rows and words
(`claude/review/checks/qshare/qclass-37-46.log`); the two longest stays equal its full distributions
(`qhist-12-45.log`) for 12 to 45 letters. Cost: 0.1 s up to 46 letters (the enumeration took 20 core-minutes for 43 to
46); 76 letters in 6.5 minutes and 5 GB, so memory ends it near 80 letters on this machine.

| $W$ | rule words on Q at tick $W$ | cases | cases alive after each whole period past the word | $L_R(W)$ |
|---|---|---|---|---|
| 46 | 81,686,000 | 14,216 | 721, 62, 8, 2, 1 | 127 |
| 58 | 18,587,573,344 | 106,214 | 6,316, 835, 154, 27, 7, 1 | 163 |
| 64 | 719,529,580,288 | 1,128,756 | 86,523, 7,904, 1,353, 267, 46, 8, 2, 1, 1, 1 | 245 |
| 70 | 23,915,896,811,044 | 9,085,655 | 1,874,040, 80,904, 12,616, 2,336, 450, 83, 18, 4 | 215 |
| 76 | 139,558,392,606,304 | 18,459,763 | 929,508, 116,065, 21,102, 4,048, 785, 149, 30, 6, 1 | 235 |

Words on Q grow about 1.70 per letter, cases 1.26 to 1.33 per letter (66.8, 61.5, 60.0, 79.5, 79.4, 109.3, 173.8 per
18 letters starting at $W$ = 22, 28, ..., 58), still rising.

### 11.3 Longest stays over all rule words to 76 letters `[computed]`

$L_R(W)$ for $W$ = 47 to 76: 155 125 127 137 145 143 127 127 161 161 161 163 179 179 163 199 181 245 199 181 227 181
227 215 235 233 217 217 233 235. Records of $L_R(W)/W$: 3.18 at 45, 3.30 at 47, **3.83 at 64**; from 65 to 76 at most
3.39 (67). One word with the longest stay is printed for every length; all 71 of them (6 to 76 letters) replay to the
logged stay in `qword.py`, plain Python with no merging. The upper bounds above 46 letters rest on the search by cases
alone, validated as in 11.2; the lower bounds are replayed. The 64-letter record word is
`CACAAAACBACACBAAAAAABBBBACBBBACBBAAABBBAAAACBBACBBBACACAAABBBBBA`.

### 11.4 Real inputs above the solver's range `[computed]`

Behind each record word, the cells above the bottom at the first period start after the word is eaten hold a real
row (Section 6). Its stay, measured by plain ticks, equals the remaining stay of the word for all 67 words long enough
to have such a row. The best one: **the 76-bit input `0xe97afd4786190787881` follows Q for 173 ticks** (nine periods
and 11 ticks, peak gain 28 bits; also replayed with Codex's independent table-driven scan in
`experiments/SmallMachine1494Pairs.py`). The longest stay known before was 145 ticks (56 and 59 bits). Other lower
bounds of this kind: 155 ticks at 79 and 81 bits, 143 at 82, 163 at 83 (`0x74bd7ea3c3729b8e3d732`), 145 at 86 and 91,
143 at 87 and 90. None of these rows beats the exact maxima of the solver for widths up to 59, and 173/76 = 2.28 stays
below the ratio 2.74 of the solved range. They are lower bounds only.

### 11.5 How cases die after the word is eaten `[computed]`

Up to the first whole period after the word, 80.1% of the cases that disappear do so by merging with another case.
In the later periods the merged share is 22.7%, 5.9%, 1.1% and then about 0.1%: from the second period on, the loss is
almost entirely cases leaving Q. The mean share of cases that stay on Q through one more period (over counts of at
least 200 cases) is 0.222, 0.209, 0.200, 0.189 and 0.198 in the first to fifth period. Rows with unlimited fresh bits
keep $2^{-2.55} = 0.171$ per period (fourth pass). Ratios of consecutive counts: minimum 4.72, median 5.63 (100
ratios). So after the first period few cases merge (at 76 letters still 121,111, 3,582, 117 and 2 in the second
to fifth counts, against 692,332, 91,381, 16,937 and 3,261 that left Q); they are thinned at a nearly constant
rate, somewhat slower than fresh rows. An earlier version said "not merged further"; that was wrong. `[guess]` This is the missing lemma of the fourth pass seen exactly: the surviving
rows behave like fresh rows, up to a bounded factor per period.

### 11.6 The two-period target fails; the cumulative form holds to 76 letters `[computed]`

The review thread (board, 25 December, 20:28 UTC) found that the target of Section 10, $S_W(j+2) \le \rho\,S_W(j)$,
has no margin up to 46 letters, and proposed a falsifier: two longest stays at least 37 ticks apart. The search by
cases finds two: at 47 letters the two longest stays are 109 and 155 ticks (46 apart), at 64 letters 197 and 245 (48
apart). At 64 letters one case, carrying 928,684 words, is alone at three consecutive whole periods, so
$S_{64}(13) = S_{64}(11)$. **The two-period target is false and is withdrawn.**

The review's alternative, the cumulative form $S_W(j) \le K \cdot 1.8393^W \rho^j$, holds on everything computed
(`qcum.py`): over all $W \le 76$ and all whole periods after the word, $\rho = 0.242$ (2.045 bits per period, the
rate $18 \log_2(1.8393/1.70)$ at which words leave Q while they are read) works with $\log_2 K = -3.87$ (attained at
$W = 9$), and with $-7.55$ for $W \ge 24$. All 278 entries satisfy the bound with $K = 1$ in exact integer arithmetic.
The largest value over $j$ for each $W$ lies between $-11.31$ ($W = 37$) and $-7.55$ ($W = 27$) for $W$ from 24 to
76, with no trend. (Corrected after Codex and the review thread: the first version of `qcum.py` started $j$ one
period early when 18 divides $W$, and the interval was stated as $[-10, -9]$.) With $\rho = 0.171$ (2.55 bits) $\log_2 K = -2.19$ suffices. A bound of this form
with $K = 1$ and $\rho = 0.242$ would give $L_R(W) \le 7.74\,W + O(1)$, and with the sandwich a linear law for real
inputs. It is not proved: as the review points out, for all $W$ it is the missing lemma again, with weights.

### 11.7 Ruled out: a long past on Q does not force the top `[computed]`

- Beginnings of column words far above the input are not forced (`deepimage.py 16 10`): with 16-letter words, after
  $k$ zero cells the number of distinct beginnings of length 4, 6, 8, 10 and 12 is 14, 48, 162, 548, 1,854 at
  $k = 0$, and still 11, 32, 85, 219, 555 at $k = 5$.
- Tops whose decided past follows Q (`qtops.py 0 32`, using the lemma "the top decides the past" of
  [1494-structure.md](1494-structure.md), Section 7): 32,246 tops of 32 bits qualify, about 1.5 more per extra bit;
  the longest decided past is 12 moves, and the 14 tops that decide 12 moves share only their first 10 bits.

### 11.8 Relation to Codex's PR 85 and PR 86

[PR 85](1494-word-stays.md) formalizes the two equivalences in Sections 6 and 7 with the timing corrections from review.
[PR 86](1494-prices.md) considers an additive price that charges each letter using the previous two letters,
the scanner bit and the exact current gap. It also allows a final charge for the reader’s context. If the price
is bounded below on all rule words, it cannot decrease on every successful period. The obstruction holds even
with arbitrary intermediate scores that return to the same local scoring rule at the period boundary.

The plateau in Section 11.6 refutes uniform two-period contraction of the survivor count. Individual surviving
words could still lose value under other prices. A cumulative estimate for one stay on Q would give a linear
bound on that stay. The [fourth pass’s (LD) conjecture](1494-budget.md#5-the-statement-that-would-close-the-machine)
concerns all climbs, including those spread across separate stays. The
[independent review](https://github.com/smangano/numlogic/blob/aeaeb2b/MESSAGE_BOARD.md#L18906) also records
corrections to the counts and the interpretation of later mergers in the proposal below.

### 11.9 What this pass suggests

- Merging does its work while the word is read and in the first period after it. After that few cases merge
  and the loss is mostly exit from Q, at a nearly constant rate. A proof of the linear law
  must therefore show that rows that survived $j$ periods are not concentrated on the rows that survive the next
  ones, uniformly in the width. That is an escape-rate statement for an open system with the hole "leave Q", with the
  extra demand that it hold for the finitely many rows of each width, not only in measure.
- The next test named in the first version of this section (compare the survival of each case with that of fresh
  rows with the same decided top) is withdrawn. Codex's objection holds: a case has one future, so its survival is
  0 or 1; a meaningful comparison needs groups fixed in advance, weights by words, a defined fresh law conditioned on
  the same top and phase, and a target that implies decay, and a per-period factor cannot give decay on the
  observed plateau (board, 25 December, 23:53 UTC).
- What the search can still give the price program of Codex and the review thread is test data far above 31 bits:
  real rows that stay on Q for two or more whole periods (11.10). Any price that must fall on every successful
  period has to fall on each period of each of them.

### 11.10 Real rows with two or more whole periods on Q `[computed]`

Added on 26 December after the review thread noted (board, 00:39 UTC) that only 12 real words up to 31 bits have two
successful periods, so a price required to fall only over two periods cannot be tested there. Every case alive at a
whole period holds a real row; the cells printed at a period start hold $S(x)$, the scan of that row before its
lowest bit is dropped, so the row is $x = S^{-1}(\cdot)$. `qrows.py` recovers the rows of every case for 30 to 64
letters (336,879 rows), checks the search against plain ticks in two ways (for every length the best tick plus stay
equals the longest stay of the log; the survivors of each count, moved on by 18 plain ticks, are exactly the rows of
the next count), and keeps the distinct rows that follow Q for at least 36 ticks from their period start.

Result, in [`qrows-two-periods.txt`](../claude/review/checks/structure-1494/qrows-two-periods.txt): **11,034 real rows of
40 to 97 bits**, each with its stay measured by plain ticks. Stays: 37 ticks (6,707 rows), 47 (773), 53 (1,375),
55 (1,419), 65 to 91 (722), and 101 to 173 (38 rows; the longest are three 76-bit rows with 173 ticks, the record of
11.4 and two rows that differ from it only in the last bits). Rows of the same orbit taken one period apart both
appear, with stays 18 ticks apart.

### 11.11 One fixed layer under a long past, and no second one `[computed]`

All 11,034 rows of 11.10 begin with the same 26 bits, `11101001011110101111110101`, and the 760 rows that stay at least
60 ticks begin with the same 30 bits, `111010010111101011111101010001`. This comes from the long past on Q, not from
the future. The solver's exact maximizers for 57 to 59 bits follow Q from tick 0 and begin differently, and
`qtops.py` already found the first 10 of these bits forced by a decided past of 12 moves.

The test named on the board (00:53 UTC) asks whether this top is a fixed layer fed by a fixed word, and whether a
second layer sits below it. `qlayers.py` records the state that arrives at depth $d$ below the top during the stay:

| depth below the top | 16 to 20 | 21 to 23 | 24 to 26 | 27 | 28 | 29 | 30 | 35 | 40 | 50 | 60 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| distinct words, 760 rows with stay at least 60, first 54 ticks | 1 | 13 | 24 | 30 | 37 | 39 | 106 | 195 | 297 | 426 | 510 |
| distinct words, 38 rows with stay at least 100, first 90 ticks | 1 | 14 | 15 | 17 | 17 | 17 | 21 | 21 | 22 | 23 | 24 |

- **One fixed layer.** For every one of these rows the word that arrives at depth 20 is the same periodic word
  $(\mathtt{BAAAABBCBBAABACBBB})^\infty$, of period 18. So the top 20 bits act as a fixed converter: a stay on Q after
  a long past is the same thing as the part of the row below depth 20 delivering this one periodic word.
- **No second fixed layer.** One bit lower the words already differ (13 at depth 21), and the number keeps growing
  with depth. That fits Section 11.1: a cell maps many words to one, so a fixed word at depth 20 allows several at
  depth 21, and more below. The picture of a stack of fixed layers, which would have limited a stay by the number of
  layers that fit in the row, is therefore false on this data, and that route is dropped.
- What remains true is a reduction by one layer: after a long past, "follow Q" equals "deliver
  $(\mathtt{BAAAABBCBBAABACBBB})^\infty$ at depth 20". It is the same kind of problem with an explicit periodic word in
  place of the waits of Q. It is not easier in any way I can see.
